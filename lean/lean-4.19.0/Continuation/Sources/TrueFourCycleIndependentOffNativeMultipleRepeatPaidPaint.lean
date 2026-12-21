module

public import TrueFourCycleIndependentOffNativeMultipleRepeatChartCoverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_fill_in_paid_image {N s : ℕ}
    (I : DegreeGatePlanLabels N s) (j : ℕ) (hj : j<s+2) :
    degreeAuxFill I j ∈ (univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := by
  refine mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,?_⟩
  simp [degreeAuxFill,hj]

/-- The paid image and the completed suffix cover the full painting:
prefix replay labels are already in the paid image, and the two
original root labels are paid slots 0 and 1. -/
theorem off_native_paid_chart_paint {N s : ℕ}
    (I : DegreeGatePlanLabels N s) (J : List (Edge×ℕ)) (u v : ℕ)
    (U : Finset ℕ) (φ : ℕ→ℕ)
    (hRoot : degreeGateCountRoot I=(u,v))
    (hPrefix : degreeGateCountPrefix I=(J.take s).map Prod.snd)
    (hFull : insert u (insert v (J.map Prod.snd).toFinset)=U.image φ) :
    let V := (univ : Finset (Fin (s+2))).image (fun i=>(I i).val)
    let W := (J.drop s).map Prod.snd
    (degreeGateCountPrefix I).toFinset⊆V ∧ V∪W.toFinset=U.image φ := by
  classical
  intro V W
  have hRoot' : (degreeAuxFill I 0,degreeAuxFill I 1)=(u,v) := hRoot
  have h0 : degreeAuxFill I 0=u := congrArg Prod.fst hRoot'
  have h1 : degreeAuxFill I 1=v := congrArg Prod.snd hRoot'
  have hSub : (degreeGateCountPrefix I).toFinset⊆V := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    apply off_native_fill_in_paid_image
    have h := List.mem_range'.mp hj
    omega
  have hImg : V = insert u (insert v (degreeGateCountPrefix I).toFinset) := by
    ext x
    simp only [mem_insert]
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      have hF : degreeAuxFill I j.val=(I j).val := by simp [degreeAuxFill,j.isLt]
      rw [←hF]
      by_cases hj : j.val=0
      · exact Or.inl ((congrArg (degreeAuxFill I) hj).trans h0)
      by_cases hj' : j.val=1
      · exact Or.inr (Or.inl ((congrArg (degreeAuxFill I) hj').trans h1))
      have hjLt : j.val<s+2 := j.isLt
      have hjR : j.val∈List.range' 2 s := List.mem_range'.mpr ⟨j.val-2,by omega,by omega⟩
      exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,hjR,rfl⟩)))
    · rintro (rfl|rfl|hx)
      · rw [←h0]; exact off_native_fill_in_paid_image I 0 (by omega)
      · rw [←h1]; exact off_native_fill_in_paid_image I 1 (by omega)
      · exact hSub hx
  refine ⟨hSub,?_⟩
  have hAppend : degreeGateCountPrefix I++W=J.map Prod.snd := by
    rw [hPrefix]
    change (J.take s).map Prod.snd++(J.drop s).map Prod.snd=_
    rw [←List.map_append,List.take_append_drop]
  rw [←hFull,←hAppend,List.toFinset_append,hImg]
  ext x
  simp [or_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
