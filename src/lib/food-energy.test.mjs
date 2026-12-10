import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { buildEnergyHistory } from "./food-energy.mjs";

const dates = Array.from({ length: 9 }, (_, index) => `2026-12-0${index + 1}`);
const snapshot = {
  schemaVersion: 1,
  reviewedOn: "2026-12-10",
  partialFoodDates: [dates[1]],
  foodGaps: [{ startDate: dates[7], endDate: dates[7], kind: "holiday" }],
  days: dates.map((date, index) => ({
    date,
    oura: {
      totalKcal: 2600 + index * 100,
      activeKcal: 400,
      coverage: index === 3 ? "extended_nonwear" : "usable",
    },
    coros: { activeKcal: 350, runCount: index % 2, runMinutes: (index % 2) * 30, runKm: (index % 2) * 5 },
  })),
};
function food(date, index) {
  return {
    kind: "food_report",
    id: `report-${index}`,
    title: "Food report",
    food_date: date,
    recorded_local_date: dates[8],
    record_scope: "reported_consumption",
    nutrition: {
      summary: { energy_kcal: 2500 + index * 100 },
      nutrients: [{ id: "energy_kcal", known_food_count: 2, food_count: 2 }],
    },
  };
}
const record = { entries: dates.map(food).filter((_, index) => index !== 7) };
record.entries.push(food(null, 9));

test("averages join eating dates to Oura total only and retain COROS context", () => {
  const { days, summary } = buildEnergyHistory(record, snapshot);
  assert.equal(summary.pairedDays, 6);
  assert.equal(summary.ouraTotalKcal - summary.foodKcal, 100);
  assert.equal(summary.run.days, 1);
  assert.equal(summary.noRun.days, 5);
  assert.equal(days[0].foodLinks[0].id, "report-0");
  assert.equal(days[1].foodStatus, "partial");
  assert.equal(days[3].ouraStatus, "incomplete");
  assert.equal(days[3].ouraTotalKcal, 2900);
  assert.equal(days[7].holiday, true);
  assert.equal(days[7].foodKcal, null);
});

test("rolling averages use seven calendar days and break at an unpaired endpoint", () => {
  const { days } = buildEnergyHistory(record, snapshot);
  assert.equal(days[5].rolling, null);
  assert.deepEqual(days[6].rolling, { foodKcal: 2840, ouraTotalKcal: 2940, pairedDays: 5 });
  assert.equal(days[7].rolling, null);
  assert.equal(days[8].rolling.pairedDays, 5);
});

test("a food correction recalculates averages and ambiguous same-day food is excluded", () => {
  const revised = structuredClone(record);
  const original = buildEnergyHistory(record, snapshot).summary;
  revised.entries[0].nutrition.summary.energy_kcal += 600;
  const updated = buildEnergyHistory(revised, snapshot).summary;
  assert.equal(updated.foodKcal - original.foodKcal, 100);
  assert.equal(updated.ouraTotalKcal, original.ouraTotalKcal);
  revised.entries.push({ ...revised.entries[0], id: "another-report" });
  const ambiguous = buildEnergyHistory(revised, snapshot);
  assert.equal(ambiguous.days[0].foodStatus, "ambiguous");
  assert.equal(ambiguous.summary.pairedDays, 5);
});

test("activity validation rejects private fields, duplicate dates and current days", () => {
  const withExtra = structuredClone(snapshot);
  withExtra.days[0].oura.timestamp = "unapproved metadata";
  assert.throws(() => buildEnergyHistory(record, withExtra), /Unexpected fields/);
  const duplicate = structuredClone(snapshot);
  duplicate.days.push(duplicate.days[0]);
  assert.throws(() => buildEnergyHistory(record, duplicate), /Duplicate/);
  const current = structuredClone(snapshot);
  current.days.at(-1).date = current.reviewedOn;
  assert.throws(() => buildEnergyHistory(record, current), /current/);
  const badDate = structuredClone(snapshot);
  badDate.days[0].date = "2026-02-30";
  assert.throws(() => buildEnergyHistory(record, badDate), /Invalid calendar date/);
});

test("checked-in public data validates against the food record", () => {
  const json = name => JSON.parse(readFileSync(new URL(`../data/nutrition/${name}.json`, import.meta.url)));
  const { days } = buildEnergyHistory(json("record"), json("energy-activity"));
  assert.ok(days.some(row => row.paired));
});
