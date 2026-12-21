module

public import TrueFourCycleLongInjectiveActualShapeEquiv
public import TrueFourCycleLongInjectivePhysicalFrameSandwich
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_physical_old_card
    (G : Graph) (u : GraphVertex G) (hS : ∀ e∈G.toFinset,e.1<e.2) (Old : Finset ℕ) :
    ((Finset.univ : Finset (effectivePhysicalSpoke G u)).filter
      (fun v=>offEndpoint u.val v.val.val∈Old)).card≤Old.card := by
  let S := (Finset.univ : Finset (effectivePhysicalSpoke G u)).filter
    (fun v=>offEndpoint u.val v.val.val∈Old)
  let e := longInjective_neighbour_spoke G u hS
  let f (v : ↥S) : ↥Old := ⟨offEndpoint u.val v.val.val.val,(mem_filter.mp v.property).2⟩
  have hf : Function.Injective f := by
    intro v w huv
    apply Subtype.ext
    apply e.symm.injective
    apply Subtype.ext
    exact congrArg (fun i : ↥Old=>i.val) huv
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Pure fixed endpoints count: its error has one power of h saving
from every forbidden-label or repeated-label incidence. The centre
`1/d` is common across roles, not the realized anchor degree. -/
theorem longInjective_physical_clean_count_relative (G : Graph) (u : GraphVertex G)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (h d : ℝ) (hh : 0<h) (hd : 0<d)
    (m q : ℕ) (hq : 2*q ≤ m+1) (x z : LongInjectiveNeighbour G u) (Old : Finset ℕ)
    (A B ξ : ℝ) (hA : 0≤A) (hB : 0≤B) (_hξ : 0≤ξ)
    (hShort : ∀ r>0,r ≤ m+1→∀ s t,((effectivePhysicalLink G u h)^r) s t≤A)
    (hLong : ∀ r≥q,r ≤ m+1→∀ s t,((effectivePhysicalLink G u h)^r) s t≤B)
    (hMix : ∀ s t,|((effectivePhysicalLink G u h)^(m+1)) s t-1/d|≤ξ/d) :
    let E := longInjective_neighbour_spoke G u hS
    let C := (Fintype.card (LongInjectiveCleanWord u h m Old (E x) (E z)):ℝ)
    |C-h^(m+1)/d|≤(ξ+(((m:ℝ)^2+(m:ℝ)*Old.card)*(A*B))*d)*(h^(m+1)/d) := by
  intro E C
  let K := effectivePhysicalLink G u h
  let U := ((m:ℝ)^2+(m:ℝ)*Old.card)*(A*B)
  have hCard := longInjective_physical_old_card G u hS Old
  obtain ⟨hL,hU⟩ := longInjective_physical_clean_count_sandwich_window G u hS h hh m q hq x z Old A B hA hB hShort hLong
  have hLoss :
      ((m:ℝ)^2+(m:ℝ)*((Finset.univ : Finset (effectivePhysicalSpoke G u)).filter
        (fun v=>offEndpoint u.val v.val.val∈Old)).card)*(A*B)≤U := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) (by positivity)) _
  have hLL : (K^(m+1)) (E x) (E z)-U≤C*(h⁻¹)^(m+1) := (sub_le_sub_left hLoss _).trans hL
  have hE (j : ℝ) : |j*(h⁻¹)^(m+1)-1/d| * h^(m+1)=|j-h^(m+1)/d| := by
    conv_lhs => rhs; rw [←abs_of_pos (pow_pos hh (m+1))]
    rw [←abs_mul]
    congr 1
    rw [inv_pow]
    have hN := (pow_pos hh (m+1)).ne'
    field_simp [hd.ne',hN]
    ring
  rw [←hE]
  have H : |C*(h⁻¹)^(m+1)-1/d|≤ξ/d+U := by
    have hhM := abs_le.mp (hMix (E x) (E z))
    apply abs_le.mpr
    constructor
    · linarith only [hhM.1,hLL]
    · have hU₀ : 0≤U := by unfold U; positivity
      linarith only [hhM.2,hU,hU₀]
  refine (mul_le_mul_of_nonneg_right H (pow_nonneg hh.le _)).trans_eq ?_
  change (ξ/d+U)*h^(m+1)=(ξ+U*d)*(h^(m+1)/d)
  field_simp [hd.ne']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
