module

public import ERStageReserve
@[expose] public section

/-! Block size is fixed before the large graph limit. A countable
family of tests can use a common growing cutoff chosen afterwards. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Real
open scoped Classical Topology

theorem choose_blocks (P : ℕ → ℕ → ℕ → Prop)
    (test : ∀ j, ∀ᶠ l in atTop, ∀ᶠ i in atTop, P j l i) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ j, ∀ᶠ i in atTop, P j (K i) i := by
  have batch (r : ℕ) : ∃ l : ℕ, r ≤ l ∧ ∀ᶠ i in atTop, ∀ j ≤ r, P j l i := by
    have top : ∀ᶠ l in atTop, ∀ j : Fin (r+1), ∀ᶠ i in atTop, P j l i :=
      eventually_all.mpr fun j => test j
    obtain ⟨l,le,h⟩ := ((eventually_ge_atTop r).and top).exists
    exact ⟨l,le,(eventually_all.mpr h).mono fun _ ok j hj => ok ⟨j,Nat.lt_succ_of_le hj⟩⟩
  choose L bounds pass using batch
  choose start valid using fun r => eventually_atTop.1 (pass r)
  let R (i : ℕ) := Nat.findGreatest (fun r => start r ≤ i) i
  have top : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (start j)] with i hi hb
    exact Nat.le_findGreatest (P:=fun r => start r ≤ i) hi hb
  refine ⟨fun i => L (R i),tendsto_atTop.2 (fun n =>
    (top.eventually (eventually_ge_atTop n)).mono fun i h => h.trans (bounds _)),?_⟩
  intro j
  filter_upwards [top.eventually (eventually_ge_atTop j),eventually_ge_atTop (start 0)] with i hi hz
  have ok : start (R i) ≤ i :=
    Nat.findGreatest_spec (P:=fun r => start r ≤ i) (Nat.zero_le i) hz
  exact valid _ i ok j hi

def precision (j : ℕ) := 1/((j:ℝ)+1)

theorem precise {ε : ℝ} (h : 0 < ε) : ∃ j, precision j < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)).exists

theorem precision_pos (j : ℕ) : 0 < precision j := by unfold precision; positivity

#print axioms choose_blocks
end Response.ERLower.Macro
