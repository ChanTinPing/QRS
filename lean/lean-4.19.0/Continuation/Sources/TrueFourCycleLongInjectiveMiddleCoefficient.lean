module

public import TrueFourCycleIndependentOffFreshActualSignedRelativeCoefficientOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- The upper side of the literal clean-cone law has no short-size
hypothesis. The usual η≤1 is only needed for a two-sided relative
estimate; imposing it here would create a gap in the middle depth. -/
theorem longInjective_actual_middle_coefficient_upper
    (g₀ : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g₀ q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] (N d : ℕ) (e : Edge) (he : e∈g₀) (p : Option Offer)
    (m n : ↥(degreeGateDirectRoster T d e p))
    (hmn : ¬DegreeGateClockCone m.1 n.1) (hnm : ¬DegreeGateClockCone n.1 m.1)
    (hDM : N+m.1.1.length+1≤d) (hDN : N+n.1.1.length+1≤d)
    (h δ ρ : ℝ) (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hTypeP : ∀ o∈degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m.1 n.1,o.2≠τ.1)
    (hTypeO : ∀ o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m.1 n.1,o.2≠τ.1)
    (hRow : ∀ j≥N,∀ (r : CutEdge g₀) (Z : Finset Offer),Z.card≤3→∀ t∈Icc (0:ℝ) 1,
      let K := degreeGateEdgeCatalog T
      |(∏ q∈(K.offers r.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j r.1 q t).toReal))-
        degreeGateModelQ h t|≤δ*degreeGateModelQ h t)
    (hHit : ∀ j≥N,∀ (r : CutEdge g₀) (q : CutFace T),q∈(physicalCatalog g₀ T hT).offers r→
      ∀ t∈Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
          j r.1 q.1 t).toReal≤ρ) :
    let U := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected U m.1 n.1
    let V := degreeGateVisitWords U e m.1 n.1
    let Z := (Finset.univ.filter fun q : ↥U=>q.1.2=τ.1).erase m |>.erase n
    let η := Real.exp (2*(V.card:ℝ)*δ)-1+2*ρ
    ∃ k,k≤m.1.1.length ∧ k≤n.1.1.length ∧ P.card=(m.1.1.length-k)+(n.1.1.length-k)+k ∧
      let H := degreeGateModelQ h 1 * degreeGateForkMass h (m.1.1.length-k) (n.1.1.length-k) k 1
      |degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p 1)))
          Z.toList ∅ a.toReal| ≤ (1+η)*H := by
  intro U P V Z η
  let σ := (-1:ℝ)^(offFreshNativeSignedExponent d m.1 n.1)
  let O := offFreshCompleteConeRoster U e m.1 n.1
  let K := degreeGateEdgeCatalog T
  let L (y : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) y
  let A := {y | DegreeGatePositiveSpine (L y) 1 m.1.1 ∧ DegreeGatePositiveSpine (L y) 1 n.1.1}
  let time (o : DegreeGateWordOffer) (y : ↥P→ℝ) := degreeGateIncoming (L y) 1 o.1
  let B (o : DegreeGateWordOffer) := {z : ↥U // DegreeGateClockCone o z.1}
  let R (o : DegreeGateWordOffer) (y : ↥P→ℝ) :=
    if o=m.1 ∨ o=n.1 then
      1-K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
        (d-o.1.length-1) (degreeGateWordEnd e o.1) o.2 (time o y)
    else (Measure.pi fun z : B o=>degreeGateMarkedClock τ.1 a m.1 n.1 z.1.1)
        {x | degreeGateFiniteConeFailure T d e
          (degreeGateRestrictedTapeExtend (fun z : B o=>z.1.1) x) (time o y) o}
  let F (y : ↥P→ℝ) := (∏ o : ↥O,R o.1 y).toReal
  let Q (y : ↥P→ℝ) := degreeGateModelQ h 1 * ∏ q : ↥P,(degreeGateModelQ h (y q))^2
  let μ : Measure (↥P→ℝ) := Measure.pi fun _ : ↥P=>clockMeasure
  have hL (o : DegreeGateWordOffer) : Measurable (fun y=>L y o) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) o
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable L (fun _=>1) m.1.1 hL measurable_const).inter
      (degree_gate_positive_spine_measurable L (fun _=>1) n.1.1 hL measurable_const)
  have hRaw := off_fresh_selected_positive_raw U m.1 n.1 τ.1 a hTypeP
  have hPay := off_fresh_native_coefficient_paid_integral T d e p τ.1 a 1 m n hmn hnm
  change _ = σ*(∫⁻ y in A,∏ o : ↥O,R o.1 y
    ∂(Measure.pi fun q : ↥P=>degreeGateMarkedClock τ.1 a m.1 n.1 q.1)).toReal at hPay
  rw [hRaw] at hPay
  have hModel := off_fresh_exact_fork_integral_one T d e p m.1 n.1 m.2 n.2 h hh
  obtain ⟨k,hkm,hkn,hPC,hK⟩ := hModel
  refine ⟨k,hkm,hkn,hPC,?_⟩
  let H := degreeGateModelQ h 1 * degreeGateForkMass h (m.1.1.length-k) (n.1.1.length-k) k 1
  change (∫⁻ y in A,ENNReal.ofReal (Q y) ∂μ)=ENNReal.ofReal H at hK
  have hH : 0≤H := by
    rw [show H=degreeGateModelQ h 1 * degreeGateForkMass h
      (m.1.1.length-k) (n.1.1.length-k) k 1 from rfl,
      degree_gate_shared_trunk_fork_mass h hh _ _ _ 1 (by norm_num),
      degree_gate_chain_mass_closed h hh _ 1 (by norm_num)]
    have hPrim : 0≤degreeGatePriorityPrimitive h 1 := by
      unfold degreeGatePriorityPrimitive
      apply div_nonneg _ (by positivity)
      exact Real.log_nonneg (by nlinarith)
    unfold degreeGateModelQ
    positivity
  have hEq (y : ↥P→ℝ) : ENNReal.ofReal (F y)=∏ o : ↥O,R o.1 y := by
    apply ENNReal.ofReal_toReal
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply Finset.prod_le_one'
    intro o _
    unfold R
    split
    · exact tsub_le_self
    · exact prob_le_one
  have hRel (y : ↥P→ℝ) (hy : y∈A) : |F y-Q y|≤η*Q y := by
    have hJ := off_fresh_actual_cone_density_relative g₀ T hT τ a N d e he p m.1 n.1 m.2 n.2
      hmn hDM hDN (L y) 1 h δ ρ (by norm_num) hy.1 hy.2 hδ₀ hδ₁ hTypeO hRow hHit
    have hQ : (degreeGateModelQ h 1 * ∏ q∈P,(degreeGateModelQ h (L y q))^2)=Q y := by
      unfold Q
      congr 1
      rw [←Finset.prod_attach P]
      apply Finset.prod_congr rfl
      intro q _
      have hE : L y q.1=y q := Subtype.val_injective.extend_apply _ _ _
      rw [hE]
    have hF : (∏ o∈O,R o y).toReal = F y := by
      rw [←Finset.prod_attach O]
      rfl
    rw [←hF, ←hQ]
    exact hJ
  have hQm : Measurable (fun y=>ENNReal.ofReal (Q y)) := by
    unfold Q degreeGateModelQ
    fun_prop
  have hη₀ : 0≤η := by
    have he := Real.one_le_exp (show 0≤2*(V.card:ℝ)*δ by positivity)
    dsimp [η]
    linarith
  have hO :
      (∫⁻ y in A,∏ o : ↥O,R o.1 y ∂μ) ≤ ENNReal.ofReal ((1+η)*H) := by
    calc
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (1+η)*ENNReal.ofReal (Q y) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with y hy
        rw [←hEq,←ENNReal.ofReal_mul (by linarith only [hη₀] : 0≤1+η)]
        apply ENNReal.ofReal_le_ofReal
        have hj := (abs_le.mp (hRel y hy)).2
        linarith only [hj]
      _ = ENNReal.ofReal (1+η)*(∫⁻ y in A,ENNReal.ofReal (Q y) ∂μ) :=
        lintegral_const_mul _ hQm
      _ = _ := by
        rw [hK,ENNReal.ofReal_mul (by linarith only [hη₀] : 0≤1+η)]
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hO
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith only [hη₀]) hH)] at hReal
  rw [hPay,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  simpa [σ,abs_pow] using hReal

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
