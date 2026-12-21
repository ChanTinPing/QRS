module

public import ZigzagPosMomTight
public import ZigzagMenuBand
@[expose] public section

/-! A fixed finite cover of the central count range suffices, even
though no common rate is assumed for the individual band estimates. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue FibreRepair

theorem cover_misses {u A B : ℕ → ℕ} {δ : ℝ}
    (_h : Peak u A δ) (hb : Peak u B (1+δ))
    (_hd : 1/3 < δ) (hd' : δ ≤ 1/2) {d : ℝ} {r : ℕ → ℕ} {ε : ℝ} (ep : 0 < ε)
    (piece : ∀ z : ℝ, rare (u:=u) fun i => band (u i) (A i) (B i) (r i) ((u i:ℝ)^d) ε z) :
    rare (u:=u) fun i => misses (u i) (A i) (B i) (r i) ((u i:ℝ)^d) (ε*scale (u i) (A i) (B i)) := by
  let S i := band (u i) (A i) (B i) (r i) ((u i:ℝ)^d) ε
  let M i := misses (u i) (A i) (B i) (r i) ((u i:ℝ)^d) (ε*scale (u i) (A i) (B i))
  refine tendsto_order.mpr ⟨fun q hq => Eventually.of_forall (fun _ => hq.trans_le
    (fraction_nonneg _)),fun q hq => ?_⟩
  let L := √(4/q)
  have lp : 0 < L := by unfold L;positivity
  have bound : 2/L^2 = q/2 := by
    rw [show L^2 = 4/q from Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  obtain ⟨t,cover⟩ := finite_bands ep L
  have small := rare_biUnion (S:=S) piece t
  unfold rare at small
  filter_upwards [hb.amount.pos,Menu.variance_eventually hb (by linarith),
      small.eventually (gt_mem_nhds (by positivity : 0 < q/2))]
    with i m var narrow
  have sub : M i ⊆ outsideCount (u i) (B i) L ∪ t.biUnion (S i) := by
    intro G hg
    by_cases big : L < |CountGate.Y (B i) G|
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,big⟩)
    obtain ⟨z,hz,hit⟩ := cover _ (le_of_not_gt big)
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hg,hit⟩⟩)
  exact (union_bound sub).trans_lt ((add_lt_add_of_le_of_lt
    ((tight m lp var).trans_eq bound) narrow).trans_eq (add_halves q))

#print axioms cover_misses

end Response.Zigzag.Replica.MenuAnchor
