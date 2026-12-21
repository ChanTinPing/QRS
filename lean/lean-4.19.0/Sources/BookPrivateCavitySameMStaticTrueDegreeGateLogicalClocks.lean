module

public import BookPrivateCavitySameMStaticTrueDegreeGateLogicalResources
public import BookPrivateCavitySameMStaticTrueDegreeGateZeroHit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_wordscan_zero_viable (e : Edge) (A : List DegreeGateWordOffer)
    (clock : DegreeGateWordOffer→ℝ) (G : Finset DegreeGateWord) (k : ℕ) (t : DegreeGateWordOffer)
    (ht : A[k]?=some t) (hN : A.Nodup)
    (hSort : A.Pairwise (fun x y=>clock x≤clock y)) (h0 : ∀ q∈A,0≤clock q)
    (hAtom : clock t=0) (hLive : degreeGateOfferWordProfile e t.1 t.2⊆G)
    (hDisj : ∀ q∈A,q≠t→clock q=0→Disjoint (degreeGateOfferWordProfile e t.1 t.2)
      (degreeGateOfferWordProfile e q.1 q.2)) :
    degreeGateOfferWordProfile e t.1 t.2⊆
      degreeGateWordScan e ((A.take k).filter (degreeGateWordEnabled e [])) G := by
  intro w hw
  apply degree_gate_wordscan_no_strike_protected e w _ G (hLive hw)
  intro q hq hqe
  have hqA := (List.mem_filter.mp hq).1
  obtain ⟨i,hi,hqi⟩ := degree_gate_take_before_nth ht q hqA
  have hqA' := List.mem_of_getElem? hqi
  have I : i<A.length := List.getElem?_eq_some_iff.mp hqi |>.choose
  have K : k<A.length := List.getElem?_eq_some_iff.mp ht |>.choose
  rw [List.getElem?_eq_getElem I] at hqi
  rw [List.getElem?_eq_getElem K] at ht
  have hqt : q≠t := by
    intro H
    subst q
    exact hi.ne ((List.Nodup.getElem_inj_iff hN).mp (Option.some.inj (hqi.trans ht.symm)))
  have hLe : clock q≤clock t := by
    rw [←Option.some.inj hqi,←Option.some.inj ht]
    exact List.pairwise_iff_getElem.mp hSort _ _ I K hi
  have hz : clock q=0 := le_antisymm (hAtom ▸ hLe) (h0 q hqA')
  exact disjoint_left.mp (hDisj q hqA' hqt hz) hw hqe

theorem degree_gate_logical_clock_relative (e : Edge) (A : List DegreeGateWordOffer)
    (clock : DegreeGateWordOffer→ℝ) (G : Finset DegreeGateWord) (hG : []∈G)
    (hLive : ∀ q∈A,degreeGateOfferWordProfile e q.1 q.2⊆G)
    (hN : A.Nodup) (hSort : A.Pairwise (fun x y=>clock x≤clock y)) (h0 : ∀ q∈A,0≤clock q)
    (hTie : ∀ t∈A,∀ q∈A,q≠t→0<clock t→clock q≠clock t)
    (hD : ∀ t∈A,∀ q∈A,q≠t→clock t=0→clock q=0→Disjoint
      (degreeGateOfferWordProfile e t.1 t.2) (degreeGateOfferWordProfile e q.1 q.2)) :
    []∈degreeGateWordScan e A G ↔
      ∀ t, ([],t)∈A → ¬(clock ([],t)=0 ∨
        ∀ r∈degreeGateFirstChildren e t, degreeGateWordChild e t r
          (A.filter fun q=>decide (clock q<clock ([],t))) G) := by
  rw [degree_gate_logical_node_chronological e A G hG]
  constructor
  · intro H t hm hHit
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hm
    by_cases hZ : clock ([],t)=0
    · have hy := degree_gate_wordscan_zero_viable e A clock G k ([],t) hk hN hSort h0 hZ
        (hLive _ hm) (fun q hq he hq0=>hD _ hm q hq he hZ hq0)
      exact H k t hk ((degree_gate_word_root_child_of_deleted e t (A.take k) G hG).mp hy)
    · have hPos := lt_of_le_of_ne (h0 _ hm) (Ne.symm hZ)
      have Hpair := hHit.resolve_left hZ
      rw [←degree_gate_positive_prefix_filter clock A hN hSort k _ hk hPos (hTie _ hm)] at Hpair
      exact H k t hk Hpair
  · intro H k t hk hPair
    have hm := List.mem_of_getElem? hk
    by_cases hZ : clock ([],t)=0
    · exact H t hm (Or.inl hZ)
    · have hPos := lt_of_le_of_ne (h0 _ hm) (Ne.symm hZ)
      rw [degree_gate_positive_prefix_filter clock A hN hSort k _ hk hPos (hTie _ hm)] at hPair
      exact H t hm (Or.inr hPair)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
