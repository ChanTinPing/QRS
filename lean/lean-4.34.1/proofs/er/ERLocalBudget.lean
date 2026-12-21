module

public import ERLocalPeel
public import ERMacroFactory
@[expose] public section

/-! The budget is deterministic and independent of the test radius.
It is computed on the true observed marginal, so different bounded
radii may use different marked realizations of the same experiment. -/
noncomputable section
namespace Response.ERLower
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    {m h k r : ℕ} [NeZero k]

def oldMin (k : ℕ) [NeZero k] (w : PairWord V m) (P : ObservedPairs m h) :=
  univ.inf' univ_nonempty (fun c : V → Fin k => (oldPairConflicts w P c).card)

theorem oldMin_le (w : PairWord V m) (P : ObservedPairs m h) :
    oldMin k w P ≤ r ↔ oldPairPossible k r w P = 1 := by
  simp [oldMin,oldPairPossible,Finset.inf'_le_iff]

def expectedMin (k : ℕ) [NeZero k] (p : Probe.Law D) (w : D → PairWord V m)
    (Q : D → Probe.Law (ObservedPairs m h)) :=
  avg p (fun z => avg (Q z) (fun P => (oldMin k (w z) P:ℝ)))

theorem expectedMin_nonneg (p : Probe.Law D) (w : D → PairWord V m)
    (Q : D → Probe.Law (ObservedPairs m h)) : 0 ≤ expectedMin k p w Q :=
  Probe.nonneg _ fun _ => Probe.nonneg _ fun _ => Nat.cast_nonneg _

theorem expectedMin_le [Nontrivial V] (p : Probe.Law D) (w : D → PairWord V m)
    (Q : D → Probe.Law (ObservedPairs m h))
    (P : D → Probe.Law (MarkedSample m k)) (proj : ∀ z, push (P z) (observe h) = Q z)
    (r : ℕ) :
    expectedMin k p w Q ≤ avg p (fun z => avg (P z) (fun s => (charge h r (w z) s:ℝ))) := by
  refine Probe.mono p fun z => ?_
  rw [← proj,avg_push]
  refine Probe.mono _ fun s => Nat.cast_le.mpr ?_
  exact (oldMin_le _ _).mpr (charge_suffices _ _ _ _)

theorem expectedMin_success (p : Probe.Law D) (w : D → PairWord V m)
    (Q : D → Probe.Law (ObservedPairs m h)) {r : ℕ}
    (hr : 4 * expectedMin k p w Q ≤ (r:ℝ)) :
    3/4 ≤ avg p (fun z => avg (Q z) (oldPairPossible k r (w z))) := by
  have one (z : D) (P : ObservedPairs m h) : ((r:ℝ)+1)*(1-oldPairPossible k r (w z) P) ≤
      oldMin k (w z) P := by
    by_cases hz : oldMin k (w z) P ≤ r
    · rw [(oldMin_le _ _).mp hz]
      simp
    have e : oldPairPossible k r (w z) P = 0 := by
      have := mt (oldMin_le (k:=k) (r:=r) (w z) P).mpr hz
      unfold oldPairPossible at *
      split at this <;> first | contradiction | simp_all
    rw [e,sub_zero,mul_one]
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hz)
  have pay := Probe.mono p fun z => Probe.mono (Q z) (one z)
  simp only [Probe.scale,Response.SATGraph.avg_sub,avg_const] at pay
  unfold expectedMin at hr
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  linarith only [hr,pay]

theorem budget_vanish {a : ℕ → ℝ} (nn : ∀ i, 0 ≤ a i)
    (ha : Tendsto (fun i => a i / (host i:ℝ)) atTop (𝓝 0)) {H : ℕ → ℕ}
    (hh : Tendsto (fun i => (H i:ℝ)/host i) atTop (𝓝 0)) :
    Tendsto (fun i => ((⌈4*a i⌉₊:ℝ)+H i)/(host i:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto host atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun i hi => by unfold host; omega
  have h := (((ha.const_mul 4).add
    (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop).add hh)
  rw [mul_zero,add_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity) ?_
  intro i
  have he := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (nn i))
  change _ ≤ 4 * (a i / host i) + (host i:ℝ)⁻¹ + H i / (host i:ℝ)
  rw [← one_div,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add he.le le_rfl) (Nat.cast_nonneg _)

#print axioms expectedMin_success
#print axioms budget_vanish
end Response.ERLower
