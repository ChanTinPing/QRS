module

public import TrueFourCycleLongInjectivePhysicalArmReverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_word_end_has_raw_birth
    (T : Finset Offer) (W : DegreeGateWord) (e : Edge) (p : Option Offer)
    (hW : degreeGateAllowedWord T e p W) (hNe : W≠[]) :
    ∃ z∈longInjectiveRawBirths e W,endpointOf (degreeGateWordEnd e W) z := by
  induction W generalizing e p with
  | nil => exact False.elim (hNe rfl)
  | cons a W ih =>
    obtain ⟨t,f⟩ := a
    obtain ⟨ht,hp,he,hf,hne,hTail⟩ := hW
    cases W with
    | nil =>
      refine ⟨degreeGateThird e t,by simp [longInjectiveRawBirths,degreeGatePhysicalWordLabels,
        degreeGatePhysicalWordLabel],?_⟩
      change endpointOf f (degreeGateThird e t)
      have hC : f∈t.edges.toFinset.erase e := Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hf⟩
      rw [(degree_gate_third_desc e t he).2.2] at hC
      change f∈({edge e.1 (degreeGateThird e t),edge e.2 (degreeGateThird e t)}:Finset Edge) at hC
      simp only [mem_insert,mem_singleton] at hC
      rcases hC with rfl|rfl <;>
        exact (longInjective_endpoint_edge_iff _ _ _).mpr (Or.inr rfl)
    | cons z W =>
      obtain ⟨w,hw,hEnd⟩ := ih f (some t) hTail (by simp)
      refine ⟨w,?_ ,hEnd⟩
      change w∈degreeGateThird e t::longInjectiveRawBirths f (z::W)
      exact List.mem_cons_of_mem _ hw

theorem longInjective_two_offer_edges_unique_anchor
    (τ : Offer) (e f : Edge) (he : e∈τ.edges) (hf : f∈τ.edges) (hNe : e≠f) :
    ∃! u,endpointOf e u ∧ endpointOf f u := by
  have ha := τ.ab
  have hb := τ.bc
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl
  · exact False.elim (hNe rfl)
  · refine ⟨τ.b,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · refine ⟨τ.a,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · refine ⟨τ.b,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · exact False.elim (hNe rfl)
  · refine ⟨τ.c,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · refine ⟨τ.a,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · refine ⟨τ.c,by simp [endpointOf],?_⟩
    intro z hz
    simp only [endpointOf] at hz
    rcases hz.1 with h|h <;> rcases hz.2 with k|k <;> omega
  · exact False.elim (hNe rfl)

/-- In the reverse direction the common anchor is forced by the
literal physical closing offer, not guessed from a reduced degree
law. Full zero defect implies the protected-birth hypotheses
in the local footprint chart; those are explicit here. -/
theorem longInjective_raw_shared_anchor
    (T : Finset Offer) (l r : Edge) (p q : Option Offer) (A B : DegreeGateWord)
    (τ : Offer) (old : Finset ℕ)
    (hL : degreeGateAllowedWord T l p A) (hR : degreeGateAllowedWord T r q B)
    (hτL : degreeGateWordEnd l A∈τ.edges) (hτR : degreeGateWordEnd r B∈τ.edges)
    (hOldL : ∀ u,endpointOf l u→u∈old) (hOldR : ∀ u,endpointOf r u→u∈old)
    (hSafe : longInjectiveProtectedArms old (longInjectiveRawBirths l A) (longInjectiveRawBirths r B))
    (hLong : A≠[]∨B≠[]) :
    ∃! u,endpointOf (degreeGateWordEnd l A) u ∧ endpointOf (degreeGateWordEnd r B) u ∧
      endpointOf l u ∧ endpointOf r u ∧
      u∉longInjectiveRawBirths l A ∧ u∉longInjectiveRawBirths r B := by
  have hDifferent : degreeGateWordEnd l A≠degreeGateWordEnd r B := by
    intro hEq
    rcases hLong with hA|hB
    · obtain ⟨z,hz,hEnd⟩ := longInjective_word_end_has_raw_birth T A l p hL hA
      have hOther := longInjective_word_end_endpoint_support T B r q hR z (hEq ▸ hEnd)
      rcases hOther with h|h
      · exact hSafe.2.2.1 z hz (hOldR z h)
      · exact List.disjoint_left.mp hSafe.2.2.2.2 hz h
    · obtain ⟨z,hz,hEnd⟩ := longInjective_word_end_has_raw_birth T B r q hR hB
      have hOther := longInjective_word_end_endpoint_support T A l p hL z (hEq.symm ▸ hEnd)
      rcases hOther with h|h
      · exact hSafe.2.2.2.1 z hz (hOldL z h)
      · exact List.disjoint_left.mp hSafe.2.2.2.2 h hz
  obtain ⟨u,⟨hEndL,hEndR⟩,hUnique⟩ :=
    longInjective_two_offer_edges_unique_anchor τ _ _ hτL hτR hDifferent
  have hLi := longInjective_word_end_endpoint_support T A l p hL u hEndL
  have hRi := longInjective_word_end_endpoint_support T B r q hR u hEndR
  have hNoL : u∉longInjectiveRawBirths l A := by
    intro hu
    rcases hRi with h|h
    · exact hSafe.2.2.1 u hu (hOldR u h)
    · exact List.disjoint_left.mp hSafe.2.2.2.2 hu h
  have hNoR : u∉longInjectiveRawBirths r B := by
    intro hu
    rcases hLi with h|h
    · exact hSafe.2.2.2.1 u hu (hOldL u h)
    · exact List.disjoint_left.mp hSafe.2.2.2.2 h hu
  exact ⟨u,⟨hEndL,hEndR,hLi.resolve_right hNoL,hRi.resolve_right hNoR,hNoL,hNoR⟩,
    fun z hz=>hUnique z ⟨hz.1,hz.2.1⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
