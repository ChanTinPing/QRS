module

public import BookPrivateCavitySameMStaticTrueDegreeGateVisitedFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_incoming_append (C : DegreeGateWordOffer→ℝ) (s : ℝ) (A B : DegreeGateWord) :
    degreeGateIncoming C s (A++B)=
      degreeGateIncoming (C∘degreeGatePrependCandidate A) (degreeGateIncoming C s A) B := by
  induction A generalizing C s with
  | nil => rfl
  | cons z A ih =>
    obtain ⟨u,r⟩ := z
    change degreeGateIncoming (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u)) (A++B) = _
    rw [ih]
    rfl

theorem degree_gate_incoming_snoc (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (a : DegreeGateWordOffer) (r : Edge) :
    degreeGateIncoming C s (a.1++[(a.2,r)])=C a := by
  rw [degree_gate_incoming_append]
  rcases a with ⟨W,t⟩
  simp [degreeGateIncoming,Function.comp_apply,degreeGatePrependCandidate]

theorem degree_gate_child_word_injective (A B : DegreeGateWordOffer) (r s : Edge)
    (h : A.1++[(A.2,r)] = B.1++[(B.2,s)]) : A=B ∧ r=s := by
  have hN := congrArg List.length h
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hN
  have hL : A.1.length=B.1.length := by omega
  have ⟨hP,hQ⟩ := List.append_inj h hL
  have hPair := (List.cons.inj hQ).1
  exact ⟨Prod.ext hP (congrArg Prod.fst hPair),congrArg Prod.snd hPair⟩

theorem degree_gate_child_words_disjoint (e : Edge) :
    Set.PairwiseDisjoint (Set.univ : Set DegreeGateWordOffer) (degreeGateChildWords e) := by
  intro A _ B _ hab
  apply Finset.disjoint_left.mpr
  intro W hA hB
  obtain ⟨r,_,hA⟩ := mem_image.mp hA
  obtain ⟨s,_,hB⟩ := mem_image.mp hB
  exact hab (degree_gate_child_word_injective A B r s (hA.trans hB.symm)).1

theorem degree_gate_positive_selected_incident (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n a : DegreeGateWordOffer)
    (h : a∈degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m n) :
    degreeGateWordEnd e a.1 ∈ a.2.edges :=
  (degree_gate_direct_roster_spec T d e p a.1 a.2).mp (mem_filter.mp h).1 |>.2.2.2.2

theorem degree_gate_visit_clock_weight {R : Type*} [CommMonoid R]
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) (Q : ℝ→R) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m n
    (∏ W ∈ degreeGateVisitWords U e m n,Q (degreeGateIncoming C s W)) =
      Q s * ∏ a ∈ P,(Q (C a))^2 := by
  intro U P
  unfold degreeGateVisitWords
  have hNil : []∉P.biUnion (degreeGateChildWords e) := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    obtain ⟨y,_,hy⟩ := mem_image.mp ha
    have h := congrArg List.length hy
    simp at h
  rw [Finset.prod_insert hNil,Finset.prod_biUnion
    (fun x _ y _ h=>degree_gate_child_words_disjoint e (Set.mem_univ x) (Set.mem_univ y) h)]
  change Q s * (∏ x∈P,∏ W∈degreeGateChildWords e x,Q (degreeGateIncoming C s W))=_
  apply congrArg (Q s * ·)
  apply Finset.prod_congr rfl
  intro a ha
  have hA := degree_gate_positive_selected_incident T d e p m n a ha
  obtain ⟨hTwo,hdiff⟩ := degree_gate_edge_catalog_children T (degreeGateWordEnd e a.1) a.2 hA
  unfold degreeGateChildWords
  rw [Finset.prod_image (fun x _ y _ h=>(degree_gate_child_word_injective a a x y h).2)]
  simp only [degree_gate_incoming_snoc]
  rw [hTwo,Finset.prod_const,Finset.card_insert_of_not_mem (by simpa using hdiff),
    Finset.card_singleton]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
