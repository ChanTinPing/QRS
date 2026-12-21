module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpineVisits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_pivot_spine_off_candidate (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (m o : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (ho : o∈degreeGateDirectRoster T d e p)
    (hSpine : degreeGateOneSpine T d e C s m)
    (hOff : degreeGateOneSpineOff T d e p C s m)
    (hV : DegreeGateSpineVisits e m.1 o.1) (hAvoid : ¬DegreeGateClockCone o m) :
    degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o := by
  induction d generalizing e p C s m o with
  | zero => simp [degreeGateDirectRoster] at ho
  | succ d ih =>
    rcases m with ⟨W,m⟩
    rcases o with ⟨V,o⟩
    cases W with
    | nil =>
      change V=[] at hV
      subst V
      have hne : o≠m := fun h=>hAvoid (Or.inl (Prod.ext rfl h))
      have ht := (degree_gate_direct_root_offer T d e p o).mp ho
      exact hOff o (mem_erase.mpr ⟨hne,ht⟩)
    | cons ur W =>
      obtain ⟨u,r⟩ := ur
      have hSpec := (degree_gate_direct_roster_spec T (d+1) e p _ m).mp hm
      obtain ⟨hT,hp,he,hr,hne,_⟩ := hSpec.1
      have hu : u∈degreeGateFirstOffers T e p := mem_filter.mpr ⟨hT,hp,he⟩
      have hr : r∈degreeGateFirstChildren e u := mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hr⟩
      change (∀ q∈(degreeGateFirstOffers T e p).erase u,degreeGateCandidateFailure T d e C s q) ∧
        degreeGateOneSpineOff T d r (some u) (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u)) (W,m) at hOff
      change 0<C ([],u) ∧ C ([],u)≤s ∧ _ ∧ _ at hSpine
      rcases hV with he|⟨y,hy,he⟩|⟨L,he,hV⟩
      · change V=[] at he
        subst V
        have hne : o≠u := by
          intro h
          subst o
          exact hAvoid (Or.inr ⟨r,List.prefix_append [(u,r)] W⟩)
        have ht := (degree_gate_direct_root_offer T d e p o).mp ho
        exact hOff.1 o (mem_erase.mpr ⟨hne,ht⟩)
      · change V=[(u,y)] at he
        subst V
        by_cases hyR : y=r
        · subst y
          have hmc := (degree_gate_direct_child_roster T d e p u r hu hr (W,m)).mp hm
          have hoc : ([],o)∈degreeGateDirectRoster T d r (some u) :=
             (degree_gate_direct_child_roster T d e p u r hu hr ([],o)).mp ho
          have hav : ¬DegreeGateClockCone ([],o) (W,m) :=
            fun h=>hAvoid (degree_gate_prepend_clock_cone [(u,r)] _ _ h)
          have hV : DegreeGateSpineVisits r W [] := by cases W <;> simp [DegreeGateSpineVisits]
          have h := ih r (some u) (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u))
            (W,m) ([],o) hmc hoc hSpine.2.2.2 hOff.2 hV hav
          have hlen : d+1-([(u,r)] : DegreeGateWord).length-1=d-1 := by simp
          unfold degreeGateFiniteConeFailure degreeGateGlobalCandidateFailure at h ⊢
          simp only [degreeGateIncoming,Prod.fst,Prod.snd,List.length_nil,Nat.sub_zero] at h ⊢
          rw [hlen]
          simpa [Function.comp_def,degreeGatePrependCandidate,degreeGateWordEnd] using h
        · have hs := hSpine.2.2.1 y hy hyR
          have hoc : ([],o)∈degreeGateDirectRoster T d y (some u) :=
            (degree_gate_direct_child_roster T d e p u y hu hy ([],o)).mp ho
          cases d with
          | zero => simp [degreeGateDirectRoster] at hoc
          | succ d =>
            have h := hs o ((degree_gate_direct_root_offer T d y (some u) o).mp hoc)
            change degreeGateCandidateFailure T d y (C∘degreeGatePrependCandidate [(u,y)]) (C ([],u)) o at h
            simpa [degreeGateFiniteConeFailure,degreeGateGlobalCandidateFailure,
              degreeGateIncoming,degreeGateWordEnd] using h
      · change V=(u,r)::L at he
        subst V
        have hmc := (degree_gate_direct_child_roster T d e p u r hu hr (W,m)).mp hm
        have hoc := (degree_gate_direct_child_roster T d e p u r hu hr (L,o)).mp ho
        have hav : ¬DegreeGateClockCone (L,o) (W,m) := by
          intro h
          exact hAvoid (degree_gate_prepend_clock_cone [(u,r)] _ _ h)
        have h := ih r (some u) (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u))
          (W,m) (L,o) hmc hoc hSpine.2.2.2 hOff.2 hV hav
        have hlen : d+1-((u,r)::L).length-1=d-L.length-1 := by simp
        unfold degreeGateFiniteConeFailure degreeGateGlobalCandidateFailure at h ⊢
        simp only [degreeGateIncoming,Prod.fst,Prod.snd]
        rw [hlen]
        have hEnd : degreeGateWordEnd e ((u,r)::L)=degreeGateWordEnd r L :=
          degree_gate_word_end_append e [(u,r)] L
        rw [hEnd]
        exact h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
