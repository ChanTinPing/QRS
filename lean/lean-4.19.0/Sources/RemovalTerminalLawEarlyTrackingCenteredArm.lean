module

public import RemovalTerminalLawEarlyTrackingCenteredExtension
public import RemovalTerminalLawEarlyTrackingArmExtensions
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- The base wedge tests exactly the two arms, not the root pair. -/
noncomputable def rootedWedgeRoster (T : Finset Offer) (e : Edge) : Finset Offer :=
  T.filter (fun t => e∈t.edges)

def rootedWedgeEdges (e : Edge) (t : Offer) : Finset Edge :=
  {wedgeArm₁ e t,wedgeArm₂ e t}

theorem rootedWedge_live_eq (T : Finset Offer) (g : Graph) (e : Edge) :
    liveRootedExtensions (rootedWedgeRoster T e) (rootedWedgeEdges e) g = allPairWedges T g e := by
  classical
  ext t
  simp only [liveRootedExtensions,rootedWedgeRoster,rootedWedgeEdges,allPairWedges,Finset.mem_filter,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ht,he⟩,h⟩
    exact ⟨ht,he,h _ (Or.inl rfl),h _ (Or.inr rfl)⟩
  · rintro ⟨ht,he,h1,h2⟩
    exact ⟨⟨ht,he⟩,fun z hz => by rcases hz with rfl|rfl <;> assumption⟩

theorem rootedWedge_live_card_two (T : Finset Offer) (g : Graph) (e : Edge) :
    ∀ t ∈ liveRootedExtensions (rootedWedgeRoster T e) (rootedWedgeEdges e) g,
      (rootedWedgeEdges e t).card=2 := by
  rw [rootedWedge_live_eq]
  intro t ht
  have hne := (wedge_arms t e (Finset.mem_filter.mp ht).2.1).2
  simp [rootedWedgeEdges,hne]

noncomputable def strictArmWitnessRoster (T : Finset Offer) (e : Edge)
    (arm : Edge → Offer → Edge) : Finset (Offer × Offer) :=
  (armWitnessRoster T e arm).filter (fun tu => tu.1≠tu.2)

theorem strictArmWitness_eq_offdiag (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge → Offer → Edge) :
    liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g =
      (liveRootedExtensions (armWitnessRoster T e arm) (armWitnessEdges e) g).filter
        (fun tu => tu.1≠tu.2) := by
  classical
  ext tu
  simp only [liveRootedExtensions,strictArmWitnessRoster,Finset.mem_filter]
  tauto

theorem strictArmWitness_card_four (T : Finset Offer) (g : Graph) (e : Edge)
    (arm : Edge → Offer → Edge)
    (harms : ∀ t, arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t) :
    ∀ tu ∈ liveRootedExtensions (strictArmWitnessRoster T e arm) (armWitnessEdges e) g,
      (armWitnessEdges e tu).card=4 := by
  rw [strictArmWitness_eq_offdiag,liveRootedExtensions_arm_eq]
  intro tu htu
  obtain ⟨ht,hd⟩ := Finset.mem_filter.mp htu
  obtain ⟨ht,hm⟩ := Finset.mem_filter.mp ht
  have he := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2.1
  have ha : wedgeArm₁ e tu.1∈tu.2.edges ∨ wedgeArm₂ e tu.1∈tu.2.edges := by
    rcases harms tu.1 with h|h
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (h ▸ hm)
  rw [armWitness_card_classify e tu.1 tu.2 he ha,ite_eq_right hd]

/-- Real two-root arm feedback on a genuine expected blend: centered
four-test-edge occurrences contract at the nominal rate 12/m. The two
remaining weighted drift residuals are explicitly exposed. -/
theorem strictArm_centered_wedge_drift (T : Finset Offer) (g : Graph) (e : Edge)
    (hnd : g.Nodup) (hne : (liveProposals T g).Nonempty)
    (arm : Edge → Offer → Edge)
    (harms : ∀ t, arm e t=wedgeArm₁ e t ∨ arm e t=wedgeArm₂ e t) (q : ℝ) :
    let A := liveProposals T g;
    let Q := (A.card:ℝ);
    let m := (g.toFinset.card:ℝ);
    let qp := q*(1-3/m)^2;
    let W (G : Graph) := ((liveRootedExtensions (strictArmWitnessRoster T e arm)
      (armWitnessEdges e) G).card:ℝ);
    let C (G : Graph) := ((allPairWedges T G e).card:ℝ);
    (∑ u ∈ A, ((W (removeOffer g u)-qp*C (removeOffer g u))-(W g-q*C g)))/Q =
      -(12/m)*(W g-q*C g) -
      rootedExtensionDriftError (strictArmWitnessRoster T e arm) (armWitnessEdges e) T g +
      qp*rootedExtensionDriftError (rootedWedgeRoster T e) (rootedWedgeEdges e) T g +
      q*(-45/m^2+54/m^3)*C g := by
  dsimp only
  have H := rootedExtension_centered_twoEdge_drift
    (strictArmWitnessRoster T e arm) (armWitnessEdges e) (rootedWedgeRoster T e)
    (rootedWedgeEdges e) T g hnd hne 2 q
    (strictArmWitness_card_four T g e arm harms) (rootedWedge_live_card_two T g e)
  dsimp only at H
  simp_rw [rootedWedge_live_eq] at H
  convert H using 1
  norm_num

end JSP960.RemovalTerminalLaw
