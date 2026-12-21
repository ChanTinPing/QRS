module

public import SATEnergyRoundedInventoryDensity
@[expose] public section

/-!
A fixed finite cutoff may increase the number of variable words by splitting high-degree
words. If that small population surplus fits within the existing isolated-word class, discard
only isolated variables to fit the ordinary side's prescribed density. Neither socket law nor
clause census changes. The allowed surplus is an explicit strict inequality on limiting masses.
-/
noncomputable section
namespace Response.SATModel.EnergyBridge
open Filter Topology

def fittingPopulation (α : ℝ) (p m : ℕ) : ℕ := min p ⌊(m:ℝ)/α⌋₊

theorem fittingPopulation_le (α : ℝ) (p m : ℕ) : fittingPopulation α p m ≤ p :=
  min_le_left _ _

theorem fittingPopulation_fitted {α : ℝ} (hα : 0<α) (p m : ℕ) :
    (fittingPopulation α p m:ℝ)*α≤m := by
  have h : (fittingPopulation α p m:ℝ) ≤ (m:ℝ)/α := by
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (div_nonneg (by positivity) hα.le))
  exact (le_div_iff₀ hα).mp h

theorem normalized_floor_natural_div
    {α M : ℝ} (hα : 0<α) (m : ℕ→ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => ((⌊(m n:ℝ)/α⌋₊:ℕ):ℝ)/n) atTop (𝓝 (M/α)) := by
  have hU : Tendsto (fun n : ℕ => ((m n:ℝ)/α)/n) atTop (𝓝 (M/α)) := by
    simpa only [div_right_comm ((m _:ℝ))] using hm.div_const α
  have hL : Tendsto (fun n : ℕ => ((m n:ℝ)/α)/n-(1:ℝ)/n) atTop (𝓝 (M/α)) := by
    simpa only [sub_zero] using hU.sub inv_nat_unit_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
    have hnr : (n:ℝ)>0 := by exact_mod_cast hn
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hnr.le
    have h := Nat.lt_floor_add_one ((m n:ℝ)/α)
    linarith only [h]
  · exact Filter.Eventually.of_forall (fun n =>
      div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg (by positivity) hα.le)) (by positivity))

theorem normalized_fittingPopulation
    {α P M : ℝ} (hα : 0<α) (p m : ℕ→ℕ)
    (hp : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 P))
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 M)) :
    Tendsto (fun n : ℕ => (fittingPopulation α (p n) (m n):ℝ)/n) atTop (𝓝 (min P (M/α))) := by
  refine (hp.min (normalized_floor_natural_div hα m hm)).congr ?_
  intro n
  rw [fittingPopulation,Nat.cast_min]
  exact ((monotone_div_right_of_nonneg (show (0:ℝ)≤n by positivity)).map_min).symm

theorem fittingPopulation_paid_by_isolates
    {α P M I : ℝ} (hα : 0<α) (p m iso : ℕ→ℕ)
    (hp : Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 P))
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 M))
    (hi : Tendsto (fun n : ℕ => (iso n:ℝ)/n) atTop (𝓝 I))
    (hslack : P-min P (M/α)<I) :
    ∀ᶠ n in atTop, p n-fittingPopulation α (p n) (m n) ≤ iso n := by
  have ht : Tendsto (fun n : ℕ => (p n:ℝ)/n-(fittingPopulation α (p n) (m n):ℝ)/n)
    atTop (𝓝 (P-min P (M/α))) := hp.sub (normalized_fittingPopulation hα p m hp hm)
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ),tendsto_order.1 (hi.sub ht) |>.1 0 (sub_pos.mpr hslack)]
    with n hn hh
  have hnr : (n:ℝ)>0 := by exact_mod_cast hn
  have hfit := fittingPopulation_le α (p n) (m n)
  have hh' : ((p n-fittingPopulation α (p n) (m n):ℕ):ℝ) ≤ iso n := by
    rw [Nat.cast_sub hfit]
    apply le_of_lt
    apply (div_lt_div_iff_of_pos_right hnr).mp
    rw [sub_div]
    exact sub_pos.mp hh
  exact_mod_cast hh'

#print axioms fittingPopulation_fitted
#print axioms normalized_fittingPopulation
#print axioms fittingPopulation_paid_by_isolates
end Response.SATModel.EnergyBridge
