module

public import TrueFourCycleIndependentOffNativeMinimalDisjointDualSwitchLock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeOfferLabels (q : Offer) : Finset ℕ := {q.a,q.b,q.c}

theorem off_native_canonical_offer_endpoints
    (q : Offer) (x y : ℕ) (h : canonicalEdge x y∈q.edges) :
    x≠y ∧ x∈offNativeOfferLabels q ∧ y∈offNativeOfferLabels q := by
  have ho (u v : ℕ) (hr : u<v) (he : canonicalEdge x y=(u,v)) :
      (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
    exact degree_gate_canonical_pair_cases x y u v (by
      simpa [canonicalEdge,min_eq_left hr.le,max_eq_right hr.le] using he)
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  have hUnion : (x=q.a∧y=q.b)∨(x=q.b∧y=q.a)∨(x=q.a∧y=q.c)∨
      (x=q.c∧y=q.a)∨(x=q.b∧y=q.c)∨(x=q.c∧y=q.b) := by
    rcases h with h|h|h <;>
      first
      | have H := ho q.a q.b q.ab h; tauto
      | have H := ho q.a q.c (q.ab.trans q.bc) h; tauto
      | have H := ho q.b q.c q.bc h; tauto
  have hab := q.ab.ne
  have hbc := q.bc.ne
  have hac := (q.ab.trans q.bc).ne
  rcases hUnion with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
    simp [offNativeOfferLabels,hab,hbc,hac,Ne.symm hab,Ne.symm hbc,Ne.symm hac]

theorem off_native_actual_painted_parent_type
    (C : DegreeGateCoverChart) (q : Offer) (hq : q∈C.roster) :
    canonicalEdge (C.φ q.a) (C.φ q.b)∈(C.physical q).edges := by
  rw [←List.mem_toFinset,←C.label q hq]
  exact mem_image.mpr ⟨(q.a,q.b),List.mem_toFinset.mpr (by simp [Offer.edges]),rfl⟩

theorem off_native_actual_disjoint_exposing_endpoint_loss
    (C : DegreeGateCoverChart) (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hType : C.physical m=C.physical n)
    (hDis : Disjoint (offExposeEndpoints (degreeGateBirthParent m))
      (offExposeEndpoints (degreeGateBirthParent n))) :
    let E := offExposeEndpoints (degreeGateBirthParent m)
    let F := offExposeEndpoints (degreeGateBirthParent n)
    let _q := C.physical m
    (E∪F).card-((E∪F).image C.φ).card =
      if canonicalEdge (C.φ m.a) (C.φ m.b)=canonicalEdge (C.φ n.a) (C.φ n.b) then 2 else 1 := by
  classical
  intro E F q
  obtain ⟨ha,ha₁,ha₂⟩ := off_native_canonical_offer_endpoints q _ _
    (off_native_actual_painted_parent_type C m hm)
  obtain ⟨hb,hb₁,hb₂⟩ := off_native_canonical_offer_endpoints q _ _
    (hType.symm ▸ off_native_actual_painted_parent_type C n hn)
  have hEC : E.card=2 := by simp [E,offExposeEndpoints,degreeGateBirthParent,m.ab.ne]
  have hFC : F.card=2 := by simp [F,offExposeEndpoints,degreeGateBirthParent,n.ab.ne]
  have hEI : Set.InjOn C.φ ↑E := by
    intro u hu v hv h
    change u∈E at hu
    change v∈E at hv
    simp only [E,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact False.elim (ha h)
    · exact False.elim (ha h.symm)
    · rfl
  have hFI : Set.InjOn C.φ ↑F := by
    intro u hu v hv h
    change u∈F at hu
    change v∈F at hv
    simp only [F,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact False.elim (hb h)
    · exact False.elim (hb h.symm)
    · rfl
  have hAll : (E∪F).image C.φ⊆offNativeOfferLabels q := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    simp only [E,F,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
      mem_union,mem_insert,mem_singleton] at hu
    rcases hu with (rfl|rfl)|(rfl|rfl)
    · exact ha₁
    · exact ha₂
    · exact hb₁
    · exact hb₂
  have hCard : (offNativeOfferLabels q).card=3 := by
    simp [offNativeOfferLabels,q.ab.ne,q.bc.ne,(q.ab.trans q.bc).ne]
  have hEquiv :
      E.image C.φ=F.image C.φ ↔
        canonicalEdge (C.φ m.a) (C.φ m.b)=canonicalEdge (C.φ n.a) (C.φ n.b) := by
    constructor
    · intro h
      have hh₁ : C.φ m.a∈F.image C.φ := by rw [←h]; simp [E,offExposeEndpoints,degreeGateBirthParent]
      have hh₂ : C.φ m.b∈F.image C.φ := by rw [←h]; simp [E,offExposeEndpoints,degreeGateBirthParent]
      simp only [F,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
        image_insert,image_singleton,mem_insert,mem_singleton] at hh₁ hh₂
      rcases hh₁ with hA|hA <;> rcases hh₂ with hB|hB
      · exact False.elim (ha (hA.trans hB.symm))
      · rw [hA,hB]
      · simp [hA,hB,canonicalEdge,min_comm,max_comm]
      · exact False.elim (ha (hA.trans hB.symm))
    · intro h
      rcases degree_gate_canonical_pair_cases _ _ _ _ h with H|H
      · simp [E,F,offExposeEndpoints,degreeGateBirthParent,H.1,H.2]
      · simp [E,F,offExposeEndpoints,degreeGateBirthParent,H.1,H.2,Finset.pair_comm]
  simpa only [hEquiv] using off_native_minimal_endpoint_loss_exact C.φ E F (offNativeOfferLabels q)
    hEC hFC hDis hEI hFI hCard hAll

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
