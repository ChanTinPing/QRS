module

public import RemovalTerminalLawEarlyTrackingNormalizedSigned
public import RemovalTerminalLawEarlyTrackingExtensions
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- A wedge rooted at a potentially absent pair, with a second triangle
rooted on one of its two tested arms. -/
noncomputable def armWitnessRoster (T : Finset Offer) (e : Edge)
    (arm : Edge → Offer → Edge) : Finset (Offer × Offer) :=
  (T ×ˢ T).filter (fun tu => e∈tu.1.edges ∧ arm e tu.1∈tu.2.edges)

noncomputable def armWitnessEdges (e : Edge) (tu : Offer × Offer) : Finset Edge :=
  insert (wedgeArm₁ e tu.1) (insert (wedgeArm₂ e tu.1) (offerEdges tu.2))

private theorem armExtensionEmpty_eq_live (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅ = liveProposals T g := by
  ext t
  simp [ordinaryChoices,liveProposals,touches]

/-- Pathwise same-index realization. A shared completion is allowed:
it does not get silently converted into a distinct-tip extension. -/
theorem liveRootedExtensions_arm_eq (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge → Offer → Edge) :
    liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g =
      ((allPairWedges T g e) ×ˢ (liveProposals T g)).filter
        (fun tu => arm e tu.1 ∈ tu.2.edges) := by
  classical
  ext tu
  obtain ⟨t,u⟩ := tu
  simp only [liveRootedExtensions,Finset.mem_filter]
  simp only [armWitnessRoster,Finset.mem_filter,Finset.mem_product,allPairWedges,liveProposals]
  simp only [armWitnessEdges]
  have he : (∀ ed ∈ insert (wedgeArm₁ e t) (insert (wedgeArm₂ e t) (offerEdges u)), ed∈g) ↔
      wedgeArm₁ e t∈g ∧ wedgeArm₂ e t∈g ∧ Eligible g u := by
    simp only [Finset.mem_insert]
    constructor
    · intro h
      exact ⟨h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl)),
        eligible_iff_edges.mpr (fun ed ht => h _ (Or.inr (Or.inr ((mem_offerEdges u ed).mpr ht))))⟩
    · rintro ⟨h₁,h₂,h₃⟩ ed (rfl|rfl|he)
      · exact h₁
      · exact h₂
      · exact eligible_iff_edges.mp h₃ _ ((mem_offerEdges u ed).mp he)
  rw [he]
  tauto

theorem armWitness_roster_card (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge → Offer → Edge) :
    (liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g).card =
      ∑ t ∈ allPairWedges T g e, ordinaryIncidence (liveProposals T g) (arm e t) := by
  classical
  rw [liveRootedExtensions_arm_eq T g e arm,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t _
  rw [ordinaryIncidence,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- One exact finite rooted family governs each of the two signed score
components at F=∅. -/
theorem rootedArmIncidence₁_eq_liveOccurrences (T : Finset Offer) (g : Graph) (e : Edge) :
    rootedArmIncidence₁ T ∅ g e =
      (liveRootedExtensions (armWitnessRoster T e wedgeArm₁) (armWitnessEdges e) g).card := by
  rw [armWitness_roster_card]
  simp only [rootedArmIncidence₁,armExtensionEmpty_eq_live,Nat.cast_sum]

theorem rootedArmIncidence₂_eq_liveOccurrences (T : Finset Offer) (g : Graph) (e : Edge) :
    rootedArmIncidence₂ T ∅ g e =
      (liveRootedExtensions (armWitnessRoster T e wedgeArm₂) (armWitnessEdges e) g).card := by
  rw [armWitness_roster_card]
  simp only [rootedArmIncidence₂,armExtensionEmpty_eq_live,Nat.cast_sum]


/-- A degenerate shared completion tests three rather than four edges;
a genuine arm extension always tests four edges. -/
theorem armWitness_card_classify (e : Edge) (t u : Offer)
    (he : e∈t.edges)
    (ha : wedgeArm₁ e t∈u.edges ∨ wedgeArm₂ e t∈u.edges) :
    (armWitnessEdges e (t,u)).card = if t=u then 3 else 4 := by
  classical
  obtain ⟨hset,hne⟩ := wedge_arms t e he
  have h₁ : wedgeArm₁ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  have h₂ : wedgeArm₂ e t ∈ t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  by_cases hu : t=u
  · subst u
    unfold armWitnessEdges
    simp only
    rw [Finset.insert_eq_of_mem ((mem_offerEdges t _).mpr h₂),
      Finset.insert_eq_of_mem ((mem_offerEdges t _).mpr h₁),card_offerEdges]
    simp
  · have hdis : ¬(wedgeArm₁ e t∈u.edges ∧ wedgeArm₂ e t∈u.edges) :=
      fun hh => hu (offer_eq_of_two_edges hne h₁ h₂ hh.1 hh.2)
    unfold armWitnessEdges
    simp only [hu,ite_false]
    rcases ha with ha|ha
    · have hb : wedgeArm₂ e t ∉ offerEdges u := fun h =>
        hdis ⟨ha,(mem_offerEdges u _).mp h⟩
      have ham : wedgeArm₁ e t ∈ insert (wedgeArm₂ e t) (offerEdges u) :=
        Finset.mem_insert_of_mem ((mem_offerEdges u _).mpr ha)
      rw [Finset.insert_eq_of_mem ham,Finset.card_insert_of_notMem hb,card_offerEdges]
    · have hb : wedgeArm₁ e t ∉ offerEdges u := fun h =>
        hdis ⟨(mem_offerEdges u _).mp h,ha⟩
      rw [Finset.insert_eq_of_mem ((mem_offerEdges u _).mpr ha),
        Finset.card_insert_of_notMem hb,card_offerEdges]

/-- Rooted arm live-occurrences split into an exactly known diagonal and
genuine four-tested-edge occurrences; this is the one-root-extension
size appropriate for the signed edge-deletion feedback. -/
theorem armWitness_offdiag_count (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge → Offer → Edge)
    (h : ∀ t, e∈t.edges → arm e t ∈ t.edges) :
    let W := liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g;
    W.card = (W.filter fun tu => tu.1≠tu.2).card +
      ((allPairWedges T g e)∩(liveProposals T g)).card := by
  classical
  let W := liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g
  have hdiag : (W.filter fun tu => tu.1=tu.2).card =
      ((allPairWedges T g e)∩(liveProposals T g)).card := by
    apply Finset.card_bij (fun tu _ => tu.1)
    · intro tu ht
      obtain ⟨ht,hi⟩ := Finset.mem_filter.mp ht
      change tu ∈ liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g at ht
      rw [liveRootedExtensions_arm_eq] at ht
      obtain ⟨ha,_⟩ := Finset.mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
      exact Finset.mem_inter.mpr ⟨h₁,by simpa only [hi] using h₂⟩
    · intro a ha b hb hab
      have h₁ := (Finset.mem_filter.mp ha).2
      have h₂ := (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (by simpa only [h₁.symm,h₂.symm] using hab)
    · intro t ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ht
      refine ⟨(t,t),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
      change (t,t) ∈ liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g
      rw [liveRootedExtensions_arm_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,
        h t (Finset.mem_filter.mp h₁).2.1⟩
  have hadd := Finset.card_filter_add_card_filter_not (s:=W)
    (fun tu => tu.1=tu.2)
  rw [hdiag] at hadd
  change W.card = (W.filter fun tu => tu.1≠tu.2).card + ((allPairWedges T g e)∩(liveProposals T g)).card
  exact hadd.symm.trans (Nat.add_comm _ _)

end JSP960.RemovalTerminalLaw
