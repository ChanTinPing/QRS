module

public import BookPrivateCavitySameMStaticTrueDegreeGateClockPrefix
public import BookPrivateCavitySameMStaticTrueDegreeGateZeroScan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_protected_edge (mask : Offer→Bool) (A : List Offer)
    (G : Finset Edge) (e : Edge) (he : e∈G) (hA : ∀ q∈A, e∉q.edges) :
    e∈degreeGateSetScan mask A G := by
  induction A generalizing G with
  | nil => exact he
  | cons q A ih =>
    apply ih
    · unfold degreeGateSetStep
      split_ifs
      · exact mem_sdiff.mpr ⟨he,fun h=>hA q (by simp) (List.mem_toFinset.mp h)⟩
      · exact he
    · exact fun t ht=>hA t (by simp [ht])

theorem degree_gate_take_before_nth {α : Type*} {A : List α} {k : ℕ} {t : α}
    (ht : A[k]?=some t) : ∀ q∈A.take k, ∃ i<k,A[i]?=some q := by
  induction A generalizing k with
  | nil => simp at ht
  | cons x A ih =>
    cases k with
    | zero => simp
    | succ k =>
      intro q hq
      simp only [List.take_succ_cons,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
      · obtain ⟨i,hi,hq⟩ := ih ht q hq
        exact ⟨i+1,Nat.succ_lt_succ hi,hq⟩

/-- An initially viable atom really strikes its entire face, even
when many other atoms tie at zero. The assumption is about distinct
physical candidates, not independence or arbitrary tie-breaking. -/
theorem degree_gate_chronological_zero_hit (mask : Offer→Bool)
    (A : List Offer) (clock : Offer→ℝ) (G : Finset Edge) (k : ℕ) (t : Offer)
    (ht : A[k]?=some t) (hN : A.Nodup)
    (hSort : A.Pairwise (fun x y=>clock x≤clock y)) (h0 : ∀ q∈A,0≤clock q)
    (hAtom : clock t=0) (hLive : t.edges.toFinset⊆G)
    (hDisj : ∀ q∈A,q≠t→clock q=0→Disjoint t.edges.toFinset q.edges.toFinset) :
    t.edges.toFinset⊆degreeGateSetScan mask (A.take k) G := by
  intro e he
  apply degree_gate_protected_edge mask _ _ _ (hLive he)
  intro q hq hqe
  obtain ⟨i,hi,hqi⟩ := degree_gate_take_before_nth ht q hq
  have hqt : q≠t := by
    intro H
    subst q
    have I : i<A.length := List.getElem?_eq_some_iff.mp hqi |>.choose
    have K : k<A.length := List.getElem?_eq_some_iff.mp ht |>.choose
    have H1 : A[i]=A[k] := by
      rw [List.getElem?_eq_getElem I] at hqi
      rw [List.getElem?_eq_getElem K] at ht
      exact Option.some.inj (hqi.trans ht.symm)
    exact hi.ne ((List.Nodup.getElem_inj_iff hN).mp H1)
  have hLe : clock q≤clock t := by
    have I : i<A.length := List.getElem?_eq_some_iff.mp hqi |>.choose
    have K : k<A.length := List.getElem?_eq_some_iff.mp ht |>.choose
    rw [List.getElem?_eq_getElem I] at hqi
    rw [List.getElem?_eq_getElem K] at ht
    rw [←Option.some.inj hqi,←Option.some.inj ht]
    exact List.pairwise_iff_getElem.mp hSort _ _ I K hi
  have hz : clock q=0 := le_antisymm (hAtom ▸ hLe) (h0 q (List.mem_of_getElem? hqi))
  exact disjoint_left.mp (hDisj q (List.mem_of_getElem? hqi) hqt hz) he (List.mem_toFinset.mpr hqe)

/-- A live physical root survives exactly when every incident zero atom is
absent and every positive candidate has a failed private child. -/
theorem degree_gate_chronological_clock_recursion (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (mask : Offer→Bool) (clock : Offer→ℝ) (A : List Offer)
    (hA : ∀ t∈A,t∈s.roster) (hN : A.Nodup) (hSort : A.Pairwise (fun x y=>clock x≤clock y))
    (h0 : ∀ t∈A,0≤clock t)
    (hTie : ∀ t∈A,∀ q∈A,q≠t→0<clock t→clock q≠clock t)
    (hD : ∀ t∈A,∀ q∈A,q≠t→clock t=0→clock q=0→Disjoint t.edges.toFinset q.edges.toFinset)
    (G : Finset Edge) (hG : G⊆s.graph.toFinset) (hRoot : (0,1)∈G)
    (hLive : ∀ t∈A,t.edges.toFinset⊆G) :
    let m := degreeGateDisableRoot mask (0,1)
    (0,1)∈degreeGateSetScan mask A G ↔
      ∀ t∈A, mask t=true → degreeGateBirthParent t=(0,1) →
        ¬(clock t=0 ∨
          (degreeGateChildTapeEvent s hs m (A.filter (fun q=>decide (clock q<clock t))) G (t.a,t.c) ∧
           degreeGateChildTapeEvent s hs m (A.filter (fun q=>decide (clock q<clock t))) G (t.b,t.c))) := by
  intro m
  have hRec := degree_gate_root_child_chronological s hs mask A hA G hG hRoot
  dsimp only at hRec
  rw [hRec]
  constructor
  · intro H t hT hMask hPar hh
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hT
    rcases hh with hZ|hPair
    · have hTouch : (0,1)∈t.edges := by rw [←hPar]; simp [degreeGateBirthParent,Offer.edges]
      have hFin := degree_gate_chronological_zero_hit m A clock G k t hk hN hSort h0 hZ
        (hLive t hT) (fun q hq hne hq0=>hD t hT q hq hne hZ hq0)
      have hOff : m t=false := by simp [m,degreeGateDisableRoot,hTouch]
      have hAT (q : Offer) (hq : q∈A.take k) := hA q (List.mem_of_mem_take hq)
      have hL := degree_gate_child_prefix_scan s hs m (A.take k) hAT G hG t (hA t hT) hOff
        (t.a,t.c) (s.live t (hA t hT)).2.2 (Or.inl rfl)
      have hR := degree_gate_child_prefix_scan s hs m (A.take k) hAT G hG t (hA t hT) hOff
        (t.b,t.c) (s.live t (hA t hT)).2.1 (Or.inr rfl)
      exact H k t hk hMask hPar ⟨hL.mp (hFin (by simp [Offer.edges])),
        hR.mp (hFin (by simp [Offer.edges]))⟩
    · by_cases hz : clock t=0
      · have ff : A.filter (fun q=>decide (clock q<clock t))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          simpa [hz] using (not_lt_of_ge (h0 q hq))
        -- Use the zero strike, irrespective of the child witness.
        have hTouch : (0,1)∈t.edges := by rw [←hPar]; simp [degreeGateBirthParent,Offer.edges]
        have hFin := degree_gate_chronological_zero_hit m A clock G k t hk hN hSort h0 hz
          (hLive t hT) (fun q hq hne hq0=>hD t hT q hq hne hz hq0)
        have hOff : m t=false := by simp [m,degreeGateDisableRoot,hTouch]
        have hAT (q : Offer) (hq : q∈A.take k) := hA q (List.mem_of_mem_take hq)
        have hL := degree_gate_child_prefix_scan s hs m (A.take k) hAT G hG t (hA t hT) hOff
          (t.a,t.c) (s.live t (hA t hT)).2.2 (Or.inl rfl)
        have hR := degree_gate_child_prefix_scan s hs m (A.take k) hAT G hG t (hA t hT) hOff
          (t.b,t.c) (s.live t (hA t hT)).2.1 (Or.inr rfl)
        exact H k t hk hMask hPar ⟨hL.mp (hFin (by simp [Offer.edges])),
          hR.mp (hFin (by simp [Offer.edges]))⟩
      · have htP := lt_of_le_of_ne (h0 t hT) (Ne.symm hz)
        rw [←degree_gate_positive_prefix_filter clock A hN hSort k t hk htP (hTie t hT)] at hPair
        exact H k t hk hMask hPar hPair
  · intro H k t hk hMask hPar hBoth
    have hT := List.mem_of_getElem? hk
    by_cases hz : clock t=0
    · exact H t hT hMask hPar (Or.inl hz)
    · have htP := lt_of_le_of_ne (h0 t hT) (Ne.symm hz)
      rw [degree_gate_positive_prefix_filter clock A hN hSort k t hk htP (hTie t hT)] at hBoth
      exact H t hT hMask hPar (Or.inr hBoth)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
