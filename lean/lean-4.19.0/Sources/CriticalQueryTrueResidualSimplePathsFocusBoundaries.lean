module

public import CriticalQueryTrueResidualSimplePathsTwoCutChart
public import CriticalQueryTrueResidualSimplePathsSparseBoundaries
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset
noncomputable section

def p3FocusBoundaryCandidates (F V : Finset ℕ) : Finset (Finset ℕ) :=
  (F.powerset ×ˢ p3SparseBoundaries V 2).image (fun x=>x.1∪x.2)

theorem p3_mem_focus_boundary_candidates (F V B : Finset ℕ) (z y : ℕ)
    (hv : B⊆V) (hB : B⊆F∪{z,y}) : B∈p3FocusBoundaryCandidates F V := by
  classical
  let C := B∩F
  let D := B\F
  have hC : C∈F.powerset := mem_powerset.mpr inter_subset_right
  have hD : D∈p3SparseBoundaries V 2 := by
    refine (p3_mem_sparse_boundaries V D 2).mpr ⟨Subset.trans sdiff_subset hv,?_⟩
    have hd : D⊆({z,y}:Finset ℕ) := by
      intro w hw
      have h := mem_sdiff.mp hw
      exact (mem_union.mp (hB h.1)).resolve_left h.2
    exact (card_le_card hd).trans ((card_insert_le _ _).trans (by simp))
  unfold p3FocusBoundaryCandidates
  refine mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hC,hD⟩,?_⟩
  ext w
  simp only [C,D,mem_union,mem_inter,mem_sdiff]
  tauto

theorem p3_focus_boundary_candidates_cap (F V : Finset ℕ) (hF : F.card≤8) :
    (p3FocusBoundaryCandidates F V).card≤2^8*(3*(V.card+1)^2) := by
  classical
  unfold p3FocusBoundaryCandidates
  calc
    _≤(F.powerset ×ˢ p3SparseBoundaries V 2).card := card_image_le
    _=2^F.card*(p3SparseBoundaries V 2).card := by rw [card_product,card_powerset]
    _≤_ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hF) (p3_sparse_boundaries_cap V 2)

end
end JSP960.TerminalDegreeAdaptive.ManySpines

