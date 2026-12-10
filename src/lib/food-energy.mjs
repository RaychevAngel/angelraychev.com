const DAY_MS = 86_400_000;
const WINDOW_DAYS = 7;
const MIN_PAIRED_DAYS = 5;

const wearNotes = {
  low_capture: "Oura recorded substantially less activity than COROS on this date.",
  no_wear: "Oura reported no ring wear for this activity day.",
  extended_nonwear: "Oura reported more than three hours without ring wear.",
};

function calendarTime(date) {
  if (typeof date !== "string" || !/^\d{4}-\d{2}-\d{2}$/.test(date)) {
    throw new Error("Expected an ISO calendar date");
  }
  const time = Date.parse(`${date}T00:00:00Z`);
  if (!Number.isFinite(time) || new Date(time).toISOString().slice(0, 10) !== date) {
    throw new Error(`Invalid calendar date: ${date}`);
  }
  return time;
}

function checkFields(row, allowed) {
  if (!row || Array.isArray(row) || typeof row !== "object"
      || Object.keys(row).length !== allowed.length
      || !allowed.every(key => Object.hasOwn(row, key))) {
    throw new Error(`Unexpected fields in energy snapshot. Expected ${allowed.join(", ")}`);
  }
}

const nonnegative = value => typeof value === "number" && Number.isFinite(value) && value >= 0;

function checkOura(oura) {
  checkFields(oura, ["totalKcal", "activeKcal", "coverage"]);
  if (!nonnegative(oura.totalKcal) || !nonnegative(oura.activeKcal)
      || oura.activeKcal > oura.totalKcal
      || !(oura.coverage === "usable" || Object.hasOwn(wearNotes, oura.coverage))) {
    throw new Error("Invalid Oura daily estimate");
  }
}

function checkCoros(coros) {
  checkFields(coros, ["activeKcal", "runCount", "runMinutes", "runKm"]);
  if (!nonnegative(coros.activeKcal)) throw new Error("Invalid COROS active estimate");
  if (coros.runCount === null && coros.runMinutes === null && coros.runKm === null) return;
  if (!Number.isInteger(coros.runCount) || coros.runCount < 0
      || !nonnegative(coros.runMinutes) || !nonnegative(coros.runKm)
      || (coros.runCount === 0 && (coros.runMinutes !== 0 || coros.runKm !== 0))) {
    throw new Error("Invalid COROS run summary");
  }
}

function indexActivity(snapshot) {
  checkFields(snapshot, ["schemaVersion", "reviewedOn", "partialFoodDates", "foodGaps", "days"]);
  if (snapshot.schemaVersion !== 1 || !Array.isArray(snapshot.days)
      || !Array.isArray(snapshot.partialFoodDates) || !Array.isArray(snapshot.foodGaps)) {
    throw new Error("Unknown food and activity snapshot format");
  }
  calendarTime(snapshot.reviewedOn);
  for (const date of snapshot.partialFoodDates) calendarTime(date);
  for (const gap of snapshot.foodGaps) {
    checkFields(gap, ["startDate", "endDate", "kind"]);
    if (calendarTime(gap.startDate) > calendarTime(gap.endDate) || gap.kind !== "holiday") {
      throw new Error("Invalid food tracking gap");
    }
  }
  const byDate = new Map();
  for (const row of snapshot.days) {
    checkFields(row, ["date", "oura", "coros"]);
    calendarTime(row.date);
    if (byDate.has(row.date) || row.date >= snapshot.reviewedOn || (row.oura === null && row.coros === null)) {
      throw new Error(`Duplicate, current, or empty activity day: ${row.date}`);
    }
    if (row.oura !== null) checkOura(row.oura);
    if (row.coros !== null) checkCoros(row.coros);
    byDate.set(row.date, row);
  }
  return byDate;
}

function indexFood(record) {
  const byDate = new Map();
  for (const entry of record.entries) {
    if (!entry.food_date || entry.kind !== "food_report") continue;
    calendarTime(entry.food_date);
    const existing = byDate.get(entry.food_date) ?? [];
    existing.push(entry);
    byDate.set(entry.food_date, existing);
  }
  return byDate;
}

function selectFood(entries, partial) {
  const foodLinks = entries.map(({ id, title }) => ({ id, title }));
  const result = (foodStatus, foodReason = null, foodKcal = null) =>
    ({ foodKcal, foodStatus, foodReason, foodLinks });
  if (entries.length === 0) return result("missing", "No food log for this date.");
  if (entries.length > 1) return result("ambiguous", "Multiple food reports share this date.");
  const [entry] = entries;
  const kcal = entry.nutrition?.summary?.energy_kcal;
  if (!nonnegative(kcal)) return result("unquantified", "No usable calorie estimate was recorded.");
  const energy = entry.nutrition.nutrients?.find(row => row.id === "energy_kcal");
  if (partial || entry.record_scope !== "reported_consumption") {
    return result("partial", "This is a subtotal from a partial food report.", kcal);
  }
  if (!energy || energy.known_food_count < energy.food_count) {
    return result("partial", "At least one reported food lacks a calorie estimate.", kcal);
  }
  return result("estimated", null, kcal);
}

function pairMeans(days) {
  if (days.length === 0) return { foodKcal: null, ouraTotalKcal: null };
  let food = 0;
  let oura = 0;
  for (const day of days) {
    food += day.foodKcal;
    oura += day.ouraTotalKcal;
  }
  return { foodKcal: food / days.length, ouraTotalKcal: oura / days.length };
}

export function buildEnergyHistory(record, snapshot) {
  const activity = indexActivity(snapshot);
  const food = indexFood(record);
  const activityDates = [...activity.keys()].sort();
  const dates = [...new Set([...food.keys(), ...activityDates])].sort();
  const partialDays = new Set(snapshot.partialFoodDates);
  const first = dates[0];
  const through = dates.at(-1) ?? null;
  const firstActivityDate = activityDates[0] ?? null;
  const days = [];
  if (first) {
    const end = calendarTime(through);
    for (let time = calendarTime(first); time <= end; time += DAY_MS) {
      const date = new Date(time).toISOString().slice(0, 10);
      const { oura, coros } = activity.get(date) ?? {};
      const foodDay = selectFood(food.get(date) ?? [], partialDays.has(date));
      const ouraStatus = !oura ? "missing" : oura.coverage === "usable" ? "usable" : "incomplete";
      const paired = foodDay.foodStatus === "estimated" && ouraStatus === "usable";
      days.push({
        date, ...foodDay, paired, ouraStatus,
        ouraReason: oura ? wearNotes[oura.coverage] ?? null : "No Oura activity record for this date.",
        ouraTotalKcal: oura?.totalKcal ?? null,
        ouraActiveKcal: oura?.activeKcal ?? null,
        corosActiveKcal: coros?.activeKcal ?? null,
        corosRunCount: coros?.runCount ?? null,
        corosRunMinutes: coros?.runMinutes ?? null,
        corosRunKm: coros?.runKm ?? null,
        holiday: snapshot.foodGaps.some(gap => date >= gap.startDate && date <= gap.endDate),
        rolling: null,
      });
      if (!paired || !firstActivityDate || time - calendarTime(firstActivityDate) < (WINDOW_DAYS - 1) * DAY_MS) continue;
      const window = days.slice(-WINDOW_DAYS).filter(day => day.paired);
      if (window.length >= MIN_PAIRED_DAYS) {
        days.at(-1).rolling = { ...pairMeans(window), pairedDays: window.length };
      }
    }
  }
  const paired = days.filter(day => day.paired);
  const run = paired.filter(day => day.corosRunCount > 0);
  const noRun = paired.filter(day => day.corosRunCount === 0);
  return {
    days, through, activityThrough: activityDates.at(-1) ?? null, reviewedOn: snapshot.reviewedOn,
    summary: {
      ...pairMeans(paired), pairedDays: paired.length,
      firstDate: paired[0]?.date ?? null, lastDate: paired.at(-1)?.date ?? null,
      run: { ...pairMeans(run), days: run.length },
      noRun: { ...pairMeans(noRun), days: noRun.length },
    },
  };
}
