module

public import TrueFourCycleForwardTrimFamily
public import BookJointSurvivalPairedCut
@[expose] public section

/-! Treat the sole resampled pivot as an actual original catalogue type.
If the completed forward geometry has no extra resources, a private
assay beginning on born spokes never reads that pivot at all (not even
in its eager list). Its removal from this assay is exact, and is not a
monotonicity claim about accepting a triangle after deleting a clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem single_pivot_seed_disables_only_itself (pivot T : Offer) :
    enabled (faceEdges pivot) T=false ↔ T=pivot := by
  classical
  constructor
  · intro hE
    have h : 1 < (faceEdges T∩faceEdges pivot).card := by
      unfold enabled at hE
      have hN : ¬ (faceEdges T∩faceEdges pivot).card < 2 := of_decide_eq_false hE
      omega
    obtain ⟨e,he,f,hf,hne⟩ := Finset.one_lt_card.mp h
    exact offer_eq_of_two_edges hne (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
      (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp hf).2
  · rintro rfl
    simp [enabled,faceEdges_card]

theorem clean_forward_assay_avoids_seed_gate_reads
    (P : Presentation O C g os) {m : ℕ} (L : BirthLog m)
    (offerSet : Finset Offer)
    {seen : Finset ℕ} {xs full : List (Action C O)}
    (hFull : Chronology P seen full) (hSub : xs⊆full)
    (hLevel : L.enrolled=advance P seen full)
    (hHost : ∀ T∈os,faceEdges T⊆L.host) (hOffer : ∀ T∈os,T∈offerSet)
    (hDisabled : ∀ T∈os,enabled L.seed T=false → faceEdges T⊆L.seed)
    (hRepair : L.repairMarks offerSet=∅)
    (root : C) (hc : Causal P.next ({root},∅) xs)
    (hRoot : NativeFocus P L offerSet root)
    (hRootOut : ∀ e∈(P.data root).focus,e∉L.seed) :
    ∀ c o,Action.read c o∈xs → enabled L.seed (P.kind o)=true := by
  let G := fun c => NativeFocus P L offerSet c ∧ ∀ e∈(P.data c).focus,e∉L.seed
  have hGate (c : C) (o : O) (ho : o∈P.catalog c) (hC : G c) :
      enabled L.seed (P.kind o)=true := by
    by_contra hn
    have hT := (P.sound c o ho).1
    obtain ⟨e,he,hO⟩ := (P.sound c o ho).2.2
    exact hC.2 e he (hDisabled _ hT (Bool.eq_false_iff.mpr hn) (mem_faceEdges.mpr hO))
  have hStart : ReadyGood (O:=O) G ({root},∅) := by
    refine ⟨?_,by simp⟩
    intro c hR
    have hEq : c=root := hR
    subst c
    exact ⟨hRoot,hRootOut⟩
  have hDown (c : C) (o : O) (ho : Action.invoke c o∈xs) (hC : G c) : G (P.next o) := by
    have hReg := hFull.invoked_face_known P (hSub ho)
    have hT := (P.sound c o hReg.1).1
    have hAd : L.asEnrollment.admitted (P.kind o) :=
      ⟨L.known_face_registered _ (hHost _ hT) (hLevel.symm ▸ hReg.2),hGate c o hReg.1 hC⟩
    obtain ⟨i,hi,_,hF⟩ := native_unmarked_children P L offerSet hReg.1 (hOffer _ hT) hAd hC.1
    have hb (b : Bool) : L.bornEdge i b∈L.ordinary ∧ L.bornEdge i b∉L.repairMarks offerSet ∧
        (L.bornEdge i b∉L.seed → ∃ T,(P.data (P.next o)).parent=some T ∧ L.ownsType (L.bornEdge i b) T) :=
      ⟨L.bornEdge_ordinary i b,by simp [hRepair],fun _ => ⟨P.kind o,P.childParent c o hReg.1,i,b,rfl,hi⟩⟩
    constructor
    · intro e he
      rw [hF] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact hb false
      · exact hb true
    · intro e he
      rw [hF] at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact L.bornEdge_not_seed i false
      · exact L.bornEdge_not_seed i true
  intro c o ho
  exact hGate c o (hFull.read_focus_known_at_end P (hSub ho)).1 ((hc.good_callers hStart hDown).1 c o ho)

end
end JSP960.TrueFourCycle
