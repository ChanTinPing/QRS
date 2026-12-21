module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectIndex
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_disabled_root_stays (mask : Offer→Bool) (e : Edge)
    (A : List Offer) (G : Finset Edge) (h : e∈G) :
    e∈degreeGateSetScan (degreeGateDisableRoot mask e) A G := by
  induction A generalizing G with
  | nil => exact h
  | cons t A ih =>
    apply ih
    unfold degreeGateSetStep
    split_ifs with hT
    · have hNot : e∉t.edges := by simpa [degreeGateDisableRoot] using (Bool.and_eq_true_iff.mp hT.1).2
      exact mem_sdiff.mpr ⟨h,fun he=>hNot (List.mem_toFinset.mp he)⟩
    · exact h

def degreeGateChildTapeEvent (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (A : List Offer) (G : Finset Edge) (e : Edge) : Prop :=
  let f := degreeGateResourceCode s hs
  let F := degreeGateCandidateCode s hs
  let R := (A.filter mask).map F
  let W := f e
  W∈degreeGateWordScan (degreeGatePaintEdge s.φ (0,1))
    (R.filter (fun q=>decide (List.IsPrefix W q.1)))
    ((G.image f).filter (fun q=>List.IsPrefix W q))

/-- At the actual candidate slot the two needed child resources can be
read from two disjoint descendant tapes; the first root strike is
exactly the first slot where both pass. This is deterministic and
makes no independence claim until the clock product is applied. -/
theorem degree_gate_root_child_chronological (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (A : List Offer) (hA : ∀ t∈A,t∈s.roster)
    (G : Finset Edge) (hG : G⊆s.graph.toFinset) (hRoot : (0,1)∈G) :
    let m := degreeGateDisableRoot mask (0,1)
    (0,1)∈degreeGateSetScan mask A G ↔
      ∀ k : ℕ,∀ t : Offer,A[k]?=some t → mask t=true → degreeGateBirthParent t=(0,1) →
        ¬(degreeGateChildTapeEvent s hs m (A.take k) G (t.a,t.c) ∧
           degreeGateChildTapeEvent s hs m (A.take k) G (t.b,t.c)) := by
  intro m
  rw [degree_gate_root_survival_iff_strike_free mask (0,1) G hRoot,degree_gate_avoid_root_prefix]
  have hPair (k : ℕ) (t : Offer) (ht : A[k]?=some t)
      (hPar : degreeGateBirthParent t=(0,1)) :
      t.edges.toFinset⊆degreeGateSetScan m (A.take k) G ↔
        degreeGateChildTapeEvent s hs m (A.take k) G (t.a,t.c) ∧
        degreeGateChildTapeEvent s hs m (A.take k) G (t.b,t.c) := by
    have htR := hA t (List.mem_of_getElem? ht)
    have hOff : m t=false := by
      have htTouch : (0,1)∈t.edges := by rw [←hPar]; simp [degreeGateBirthParent,Offer.edges]
      simp [m,degreeGateDisableRoot,htTouch]
    have hAt (q : Offer) (hq : q∈A.take k) := hA q (List.mem_of_mem_take hq)
    have hLeft := degree_gate_child_prefix_scan s hs m (A.take k) hAt G hG t htR hOff
      (t.a,t.c) (s.live t htR).2.2 (Or.inl rfl)
    have hRight := degree_gate_child_prefix_scan s hs m (A.take k) hAt G hG t htR hOff
      (t.b,t.c) (s.live t htR).2.1 (Or.inr rfl)
    have hFull : (0,1)∈degreeGateSetScan m (A.take k) G :=
      degree_gate_disabled_root_stays mask _ _ _ hRoot
    change _ ↔ _ at hLeft hRight
    have hPE : (t.a,t.b)=(0,1) := hPar
    simp only [degreeGateChildTapeEvent]
    rw [←hLeft,←hRight]
    constructor
    · intro h
      exact ⟨h (List.mem_toFinset.mpr (by simp [Offer.edges])),
        h (List.mem_toFinset.mpr (by simp [Offer.edges]))⟩
    · rintro ⟨hL,hR⟩ r hr
      have hr' : r=(t.a,t.b) ∨ r=(t.b,t.c) ∨ r=(t.a,t.c) := by
        simpa [Offer.edges] using List.mem_toFinset.mp hr
      rcases hr' with rfl|rfl|rfl
      · exact hPE.symm ▸ hFull
      · exact hR
      · exact hL
  constructor
  · intro H k t ht hMask hPar hBoth
    apply H k t ht
    exact ⟨hMask,(hPair k t ht hPar).mpr hBoth,by rw [←hPar]; simp [degreeGateBirthParent,Offer.edges]⟩
  · intro H k t ht hStrike
    have htC : (0,1)=degreeGateBirthParent t ∨ degreeGateBirthChild t (0,1) := by
      simpa [degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using hStrike.2.2
    have hPar : degreeGateBirthParent t=(0,1) := by
      rcases htC with h|h
      · exact h.symm
      · exact False.elim (degree_gate_child_ne_root _ _ h rfl)
    exact H k t ht hStrike.1 hPar ((hPair k t ht hPar).mp hStrike.2.1)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
