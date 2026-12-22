module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualClockTape
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal
noncomputable section

def degreeGateNativeAtlas (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    {t // t∈c.roster} ≃ {q // q∈degreeGateDirectRoster T d (canonicalEdge u v) none} := by
  intro c
  let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
  let F := degreeGateCandidateCode c hc
  let eq := degree_gate_cover_direct_roster u v s0 T d
  let g (t : {t // t∈c.roster}) : {q // q∈degreeGateDirectRoster T d (canonicalEdge u v) none} :=
    ⟨F t.1,eq ▸ mem_image_of_mem _ t.2⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    exact Subtype.ext (degree_gate_candidate_code_inj c hc x.2 y.2 (congrArg Subtype.val hxy))
  · intro y
    have hy : y.1∈c.roster.image F := eq.symm ▸ y.2
    obtain ⟨t,ht,hEq⟩ := mem_image.mp hy
    exact ⟨⟨t,ht⟩,Subtype.ext hEq⟩

def degreeGateNativeTapeIndex (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    (degreeGateEdgeCatalog T).GatedTapeIndex d (canonicalEdge u v) none ≃ {t // t∈c.roster} :=
  (degreeGateCatalogRosterEquiv T d (canonicalEdge u v) none).trans (degreeGateNativeAtlas u v s0 T d).symm

theorem degree_gate_native_tape_target_type (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    ∀ i : (degreeGateEdgeCatalog T).GatedTapeIndex d (canonicalEdge u v) none,
      c.physical (degreeGateNativeTapeIndex u v s0 T d i).1 =
        (degreeGateEdgeCatalog T).gatedTapeTag d (canonicalEdge u v) none i := by
  intro c i
  let h := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
  let j := degreeGateNativeTapeIndex u v s0 T d i
  have hJ : degreeGateCandidateCode c h j.1=degreeGateCatalogAddress T d (canonicalEdge u v) none i := by
    change (degreeGateNativeAtlas u v s0 T d j).1=_
    dsimp only [j,degreeGateNativeTapeIndex,Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  have ht : j.1∈c.roster := j.2
  change c.physical j.1=_
  rw [←degree_gate_catalog_address_tag,←hJ]
  simp only [degreeGateCandidateCode,dite_eq_left ht,degreeGateOfferAddress]

/-- The product measure on actual chart occurrences is the genuine
push-forward of the independent, child-indexed private tape measure. -/
theorem degree_gate_native_tape_measure (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (μ : Offer→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)] :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let K := degreeGateEdgeCatalog T
    let e := canonicalEdge u v
    MeasurePreserving (fun x : K.PrivateTape d e none=>fun j : {t // t∈c.roster} =>
      K.flattenGatedTape d e none x ((degreeGateNativeTapeIndex u v s0 T d).symm j))
      (K.gatedTapeLaw μ d e none) (Measure.pi fun j=>μ (c.physical j.1)) := by
  intro c K e
  let g := degreeGateNativeTapeIndex u v s0 T d
  have hTy : ∀ i,μ (K.gatedTapeTag d e none i)=μ (c.physical (g i).1) :=
    fun i=>congrArg μ (degree_gate_native_tape_target_type u v s0 T d i).symm
  have hFlat := gated_tape_flatten_measure K μ d e none
  have hRe := MeasureTheory.measurePreserving_piCongrLeft
    (fun j : {t // t∈c.roster} => μ (c.physical j.1)) g
  have H : (Measure.pi fun i=>μ (K.gatedTapeTag d e none i)) =
      Measure.pi (fun i=>μ (c.physical (g i).1)) := congrArg Measure.pi (funext hTy)
  rw [H] at hFlat
  have hF : ((MeasurableEquiv.piCongrLeft (fun _ : {t // t∈c.roster}=>ℝ) g) ∘
      K.flattenGatedTape d e none) = (fun x j=>K.flattenGatedTape d e none x (g.symm j)) := by
    funext x j
    obtain ⟨i,rfl⟩ := g.surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply g _ i
  rw [←hF]
  exact hRe.comp hFlat

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
