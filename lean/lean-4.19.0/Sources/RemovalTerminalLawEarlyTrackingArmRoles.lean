module

public import RemovalTerminalLawEarlyTrackingArmFibers
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

noncomputable def newArmEdges (arm : Edge→Offer→Edge) (e : Edge) (tu : Offer × Offer) : Finset Edge :=
  (offerEdges tu.2).erase (arm e tu.1)

theorem strictArm_roles_partition (e : Edge) (t u : Offer)
    (arm : Edge→Offer→Edge) (he : e∈t.edges)
    (harms : arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t)
    (ha : arm e t ∈ u.edges) (hd : t≠u) :
    armWitnessEdges e (t,u) = rootedWedgeEdges e t ∪ newArmEdges arm e (t,u) ∧
    Disjoint (rootedWedgeEdges e t) (newArmEdges arm e (t,u)) ∧
    (newArmEdges arm e (t,u)).card=2 := by
  classical
  obtain ⟨hset,hne⟩ := wedge_arms t e he
  have ht₁ : wedgeArm₁ e t∈t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  have ht₂ : wedgeArm₂ e t∈t.edges := List.mem_toFinset.mp (hset.symm ▸ (by simp))
  have hu := (mem_offerEdges u _).mpr ha
  refine ⟨?_,?_,?_⟩
  · ext ed
    simp only [armWitnessEdges,rootedWedgeEdges,newArmEdges,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_union,Finset.mem_erase]
    constructor
    · rintro (h|h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · by_cases h' : ed=arm e t
        · exact Or.inl (harms.elim (fun x => Or.inl (h'.trans x)) (fun x => Or.inr (h'.trans x)))
        · exact Or.inr ⟨h',h⟩
    · rintro ((h|h)|⟨_,h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rw [Finset.disjoint_left]
    intro ed hd₁ hd₂
    have hn := Finset.mem_erase.mp hd₂
    have hew : ed∈t.edges := by
      simp [rootedWedgeEdges] at hd₁
      rcases hd₁ with h|h <;> simpa [h] using (show ed∈t.edges from by
        first | rw [h]; exact ht₁ | rw [h]; exact ht₂)
    have har : arm e t∈t.edges := harms.elim (fun h => h ▸ ht₁) (fun h => h ▸ ht₂)
    exact hd (offer_eq_of_two_edges hn.1 hew har ((mem_offerEdges u _).mp hn.2) ha)
  · change ((offerEdges u).erase (arm e t)).card=2
    have hh := Finset.card_erase_add_one hu
    rw [card_offerEdges] at hh
    omega

/-- Exact inherited vs newly introduced edge-role signed split. The new
roles remain a real weighted observable on the larger family. -/
theorem strictArm_signed_roles (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge→Offer→Edge)
    (harms : ∀ t, arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t)
    (w : Edge→ℝ) (q : ℝ) :
    let B := allPairWedges T g e;
    let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g;
    (∑ tu ∈ W, ∑ ed ∈ armWitnessEdges e tu, w ed) -
      q*(∑ t ∈ B, ∑ ed ∈ rootedWedgeEdges e t, w ed) =
      (∑ t ∈ B, (((((liveProposals T g).filter fun u => arm e t∈u.edges).erase t).card:ℝ)-q)*
        (∑ ed ∈ rootedWedgeEdges e t, w ed)) +
      ∑ tu ∈ W, ∑ ed ∈ newArmEdges arm e tu, w ed := by
  classical
  let B := allPairWedges T g e
  let W := liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g
  let φ (t : Offer) := ∑ ed ∈ rootedWedgeEdges e t, w ed
  let ψ (tu : Offer × Offer) := ∑ ed ∈ newArmEdges arm e tu, w ed
  have h (tu : Offer × Offer) (htu : tu∈W) :
      (∑ ed ∈ armWitnessEdges e tu, w ed) = φ tu.1 + ψ tu := by
    change tu ∈ liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g at htu
    rw [strictArmWitness_eq_offdiag,liveRootedExtensions_arm_eq] at htu
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp htu
    obtain ⟨ht,ha⟩ := Finset.mem_filter.mp ht
    have he := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2.1
    obtain ⟨hset,hdis,_⟩ := strictArm_roles_partition e tu.1 tu.2 arm he (harms tu.1) ha hd
    obtain ⟨_,_⟩ := tu
    rw [hset,Finset.sum_union hdis]
  change (∑ tu ∈ W, ∑ ed ∈ armWitnessEdges e tu, w ed) - q*(∑ t ∈ B, φ t) = _
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  have H := strictArm_inherited_weight T g e arm φ q
  dsimp only at H
  rw [add_sub_right_comm,H]

end JSP960.RemovalTerminalLaw
