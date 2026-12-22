module

public import CriticalQueryActualLateGenerationCut
public import CriticalQueryPrivateCodegreeCenter
@[expose] public section

/-! Physical old-neighborhood losses for exact candidate slots. Every
lost shared neighbor is charged to a genuine previously processed row.
The separate forced-root exclusion is stated explicitly. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def tripleCodegree (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℕ :=
  (neighbors G x ∩ neighbors G y ∩ neighbors G z).card

theorem exact_fresh_codegree_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (D R : Finset V) (x y : V)
    (hNoForce : Disjoint (neighbors G x ∩ neighbors G y) R) :
    let U := actualUnseen G (univ : Finset V) D R
    ((neighbors G x ∩ neighbors G y).card:ℝ)-((hostHits G x U ∩ neighbors G y).card:ℝ)≤
      ∑ z∈D,(tripleCodegree G x y z:ℝ) := by
  dsimp only
  let U := actualUnseen G (univ : Finset V) D R
  let A := neighbors G x∩neighbors G y
  let H := hostHits G x U∩neighbors G y
  have hH : H⊆A := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,hy⟩
  have hs : A\H⊆D.biUnion (fun z=>A∩neighbors G z) := by
    intro w hw
    obtain ⟨hA,hNot⟩ := mem_sdiff.mp hw
    have hn : w∉U := by
      intro hu
      apply hNot
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨hu,?_⟩,(mem_inter.mp hA).2⟩
      exact (mem_filter.mp (mem_inter.mp hA).1).2
    have hR : w∉R := fun hr=>disjoint_left.mp hNoForce hA hr
    have hm : w∈neighborUnion G (univ : Finset V) D := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨mem_univ _,notMem_union.mpr ⟨hR,h⟩⟩)
    obtain ⟨z,hz,hwz⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hA,hwz⟩⟩
  have hCard : (A\H).card≤∑ z∈D,tripleCodegree G x y z :=
    (card_le_card hs).trans card_biUnion_le
  change (A.card:ℝ)-(H.card:ℝ)≤_
  rw [←Nat.cast_sub (card_le_card hH),←card_sdiff_of_subset hH]
  exact_mod_cast hCard

omit [Fintype V] [DecidableEq V] in
theorem exact_fresh_to_raw_rate (full fresh d F : ℝ)
    (hf : 0≤fresh) (h : fresh≤full) (hd : 0<d) (hF : 0<F) :
    |fresh/F-full/d|≤(full-fresh)/F+full*|d-F|/(d*F) := by
  have he : fresh/F-full/d=(fresh-full)/F+full*(d-F)/(d*F) := by
    field_simp [hd.ne',hF.ne']
    ring
  rw [he]
  apply (abs_add_le _ _).trans_eq
  rw [abs_div,abs_of_pos hF,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
    abs_div,abs_mul,abs_of_nonneg (hf.trans h),abs_of_pos (mul_pos hd hF)]

#print axioms exact_fresh_codegree_loss
#print axioms exact_fresh_to_raw_rate
end
end JSP960.CriticalQuery.FixedSample
