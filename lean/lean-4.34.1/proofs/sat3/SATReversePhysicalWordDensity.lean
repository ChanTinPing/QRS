module

public import SATReversePhysicalWordBase
@[expose] public section

/-! An incoming word from the actual port law sees only positive
letters. Its mass already includes the public type. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge Set
namespace Response.SATModel.ReverseReport.BayesProof

variable {d n : ℕ} {Γ : SignedReports d}

def Prior (Γ : SignedReports d) : Prop :=
  ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j}

theorem live (hΓ : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j})
    (s : Bool) (t : PublicType) (w : Fin t.1→SignedLiteralEdgeReport d)
    (hw : wordRate d s t w ≠ 0) (i : Fin t.1) :
    posteriorBarycentre (Γ (!s) : Measure _) (w i) ≠ 0 := by
  rw [hΓ]
  intro hz
  have ht := wordMass_le_actualSocket ((nativeLiteralWordSides d).law s) ⟨t.1,w⟩ i
  rw [(nativeLiteralWordSides d).same s] at ht
  change _ ≤ realSignedSocketIntensity d {w i} at ht
  rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,hz,mul_zero] at ht
  apply hw
  simp [wordRate,le_antisymm ht bot_le]

theorem rate_lt_top (d : ℕ) (s : Bool) (t : PublicType) (i : Fin t.1) :
    (∑' w,wordRate d s t w)<∞ := by
  let W := nativeLiteralWordSides d
  let μ := W.law s
  let Z := atWordPortLaw μ
  let φ := fun w : Fin t.1→SignedLiteralEdgeReport d =>
    (⟨⟨t.1,w⟩,i⟩ : AtWordPort (SignedLiteralEdgeReport d))
  have hi : Function.Injective φ := by
    intro w z h
    have he : (⟨t.1,w⟩ : CountedReport (SignedLiteralEdgeReport d)) = ⟨t.1,z⟩ := congrArg AtWordPort.fst h
    exact eq_of_heq (Sigma.mk.inj he).2
  have he : Z univ=W.ports univ := by
    rw [← W.same s,← atWordPort_map]
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,preimage_univ]
  let _ := W.finitePorts
  refine lt_of_le_of_lt ?_ ((he.trans_lt (measure_lt_top W.ports univ)))
  have ht : (∑' p,Z {p}) = Z univ := by
    simpa using (lintegral_countable' (μ:=Z) (fun _=>1)).symm
  rw [← ht]
  refine le_trans ?_ ((_root_.tsum_comp_le_tsum_of_injective (α := ENNReal)) hi _)
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun w=>?_
  change wordRate d s t w ≤ atWordPortLaw μ {φ w}
  rw [atWordPort_singleton,wordRate]
  split
  · exact le_rfl
  · exact bot_le

abbrev Input (d : ℕ) {n : ℕ} (i : Fin n) := OtherSlots i → CompactPosterior (SignedLiteralEdgeReport d)

def base (Γ : SignedReports d) (s : Bool) (i : Fin n) : Measure (Input d i) :=
  Measure.pi (fun _ : OtherSlots i => (Γ (!s) : Measure (CompactPosterior (SignedLiteralEdgeReport d))))

def ratio (Γ : SignedReports d) (s : Bool) (i : Fin n) (w : Fin n → SignedLiteralEdgeReport d)
    (u : Input d i) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ k : OtherSlots i,
    posteriorWordSlotLikelihood (fun _ => Γ (!s)) (fun t : OtherSlots i => w t.val) k (u k))

theorem ratio_meas (Γ : SignedReports d) (s : Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d) : Measurable (ratio Γ s i w) := by
  unfold ratio
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro k _
  exact ((NNReal.continuous_coe.measurable.comp (compactPosteriorCoeff (w k.val)).continuous.measurable).comp
    (measurable_pi_apply k)).div measurable_const

theorem density_meas (Γ : SignedReports d) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d) :
    Measurable (fun u=>density Γ s signs i u w) :=
  measurable_const.mul (ratio_meas Γ s i w)

theorem tilted_density (hΓ : Prior Γ) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d) (hw : wordRate d s ⟨n,signs⟩ w ≠ 0) :
    tiltedInputs Γ s ⟨⟨n,w⟩,i⟩ = (base Γ s i).withDensity (ratio Γ s i w) :=
  positiveWord_independent_report_density (fun _=>Γ (!s)) (fun k : OtherSlots i=>w k.val)
    (fun k=>live hΓ s ⟨n,signs⟩ w hw k.val)

theorem independent_prob {I X : Type} [Fintype I] [MeasurableSpace X] (μ : I → Measure X)
    (h : ∀ i,IsProbabilityMeasure (μ i)) : IsProbabilityMeasure (Measure.pi μ) := by
  infer_instance

theorem ratio_mass_general {D J : Type} [Fintype D] [Countable J]
    (G : D → ProbabilityMeasure (CompactPosterior J)) (x : D→J)
    (hx : ∀ i,posteriorBarycentre (G i : Measure _) (x i)≠0) :
    (∫⁻ u, ENNReal.ofReal (∏ k,posteriorWordSlotLikelihood G x k (u k))
      ∂Measure.pi (fun k=>(G k : Measure (CompactPosterior J))))=1 := by
  have hh := positiveWord_independent_report_density G x hx
  let θ (k : D) : Measure (CompactPosterior J) := posteriorPortTilt (G k : Measure _) (x k)
  let _ (k : D) : IsProbabilityMeasure (θ k) :=
    posteriorPortTilt_probability (G k : Measure (CompactPosterior J)) (x k) (hx k)
  have h1 : Measure.pi θ Set.univ = 1 := measure_univ
  change Measure.pi θ = _ at hh
  rw [hh,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h1
  exact h1

theorem density_mass (hΓ : Prior Γ) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d) :
    (∫⁻ u,density Γ s signs i u w ∂base Γ s i) = wordRate d s ⟨n,signs⟩ w := by
  change (∫⁻ u,wordRate d s ⟨n,signs⟩ w * ratio Γ s i w u ∂base Γ s i) = _
  rw [lintegral_const_mul _ (ratio_meas Γ s i w)]
  by_cases hw : wordRate d s ⟨n,signs⟩ w=0
  · rw [hw,zero_mul]
  have h1 : (∫⁻ u,ratio Γ s i w u ∂base Γ s i)=1 :=
    ratio_mass_general (fun _=>Γ (!s)) (fun k : OtherSlots i=>w k.val)
      (fun k=>live hΓ s ⟨n,signs⟩ w hw k.val)
  rw [h1,mul_one]

theorem ae_total (hΓ : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j})
    (s : Bool) (signs : Fin n → Bool) (i : Fin n) :
    ∀ᵐ u ∂base Γ s i,(∑' w,density Γ s signs i u w)≠∞ := by
  have hM := density_meas Γ s signs i
  have ht : (∫⁻ u,∑' w,density Γ s signs i u w ∂base Γ s i)<∞ := by
    rw [lintegral_tsum (fun w=>(hM w).aemeasurable)]
    simp_rw [density_mass hΓ]
    exact rate_lt_top d s ⟨n,signs⟩ i
  exact (ae_lt_top (Measurable.tsum hM) ht.ne).mono fun _ h=>h.ne

#print axioms live
#print axioms ae_total
end Response.SATModel.ReverseReport.BayesProof
