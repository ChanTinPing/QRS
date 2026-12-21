module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalWeightedColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_finite_mark_partition {E T : Type} [Fintype E] [Fintype T] [DecidableEq T]
    (C : Catalog (E:=E) (T:=T))
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (f : C.GateMark→ℝ) :
    (∑ i,f i)=∑ e : E,∑ i∈(C.degreeGateIncidence H).faces e,f i := by
  have hUnion : (univ:Finset C.GateMark)=(univ:Finset E).biUnion (C.degreeGateIncidence H).faces := by
    ext i
    simp only [mem_univ,true_iff,mem_biUnion,true_and]
    refine ⟨i.1.1,?_⟩
    apply mem_image.mpr
    exact ⟨⟨i.1.2,i.2⟩,mem_attach _ _,by cases i; rfl⟩
  conv_lhs => rw [hUnion]
  exact sum_biUnion fun i _ j _ hne=>disjoint_left.mpr
    (fun v hv hV=>hne ((degree_gate_incidence_face_row C H i v hv).symm.trans
      (degree_gate_incidence_face_row C H j v hV)))

theorem degree_gate_physical_mark_triangle_fiber (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (q : CutFace T) :
    let C := physicalCatalog g T hw
    ((univ:Finset C.GateMark).filter (fun i=>i.1.2=q)).card≤3 := by
  intro C
  let R := (univ:Finset C.GateMark).filter (fun i=>i.1.2=q)
  let f (i : {i // i∈R}) : {e // e∈physicalFace g T hw q} :=
    ⟨i.1.1.1,(mem_physicalFace g T hw q i.1.1.1).mpr
      ((mem_physicalCatalog g T hw q i.1.1.1).mp ((mem_filter.mp i.2).2 ▸ i.1.2))⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val he
    · exact ((mem_filter.mp x.2).2).trans ((mem_filter.mp y.2).2).symm
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe,physicalFace_card g T hw] at hh
  exact hh

theorem degree_gate_physical_mark_same_offer_l1 (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) :
    let C := physicalCatalog g T hw
    ∀ F : C.GateMark→C.GateMark,(∀ i,(F i).1.2=i.1.2)→
      ∀ f : C.GateMark→ℝ,(∀ i,0≤f i)→(∑ i,f (F i))≤3*(∑ i,f i) := by
  intro C F hF f hf
  rw [←sum_fiberwise_of_maps_to' (s:=univ) (t:=univ) (g:=F) (fun _ _=>mem_univ _) f]
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hj : ((univ:Finset C.GateMark).filter fun i=>F i=j).card≤3 := by
    refine (card_le_card ?_).trans (degree_gate_physical_mark_triangle_fiber g T hw j.1.2)
    intro i hi
    have hI := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,(hF i).symm.trans (congrArg (fun x : C.GateMark=>x.1.2) hI)⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hf j)

end
end JSP960.BookPrivateCavity
