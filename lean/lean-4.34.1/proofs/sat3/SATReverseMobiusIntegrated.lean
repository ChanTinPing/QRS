module

public import SATReversePaidHellinger
public import SATReversePathEndpoints
public import SATReverseMobiusReady
@[expose] public section

/-! End-to-end analytic converter for a real finite path-counting
measure, once its squared derivative estimate has been established by
the actual Palm law. No lower cutoffs on fields are needed. -/
noncomputable section
open scoped Topology
open Set MeasureTheory Filter Real
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem mobiusPathHellinger {T : Ω → LeafMobius} {X Y : Ω → ℝ} {η B : ℝ}
    (hη : 0<η) (hB : 0≤B)
    (hCoeffA : Measurable (fun z => (T z).a)) (hCoeffB : Measurable (fun z => (T z).b))
    (hCoeffC : Measurable (fun z => (T z).c)) (hCoeffD : Measurable (fun z => (T z).d))
    (hX : Measurable X) (hY : Measurable Y)
    (hInputs : ∀ᵐ z ∂μ,X z∈Icc 0 1 ∧ Y z∈Icc 0 1)
    (hPaths : ∀ᵐ z ∂μ, (∀ x∈Icc (0:ℝ) 1,0<(T z).den x) ∧
      (T z).eval 0∈Icc 0 1 ∧ (T z).eval 1∈Icc 0 1)
    (hCharge : ∀ x∈Ioo (0:ℝ) 1,
      let P := fun z => (T z).slope x^2 * max 0 (twoEndFee η ((T z).eval x))
      Integrable P μ ∧ (∫ z,P z ∂μ)≤B*twoEndFee η x) :
    (∫ z,bernRootSq ((T z).eval (X z)) ((T z).eval (Y z)) ∂μ)≤
      (π/2)^2*((max 1 η⁻¹)*(max 1 η)*B) := by
  let F := fun z => (T z).eval
  let R := fun z => (T z).slope
  have hF : Measurable (fun p : Ω × ℝ => F p.1 p.2) := by
    unfold F LeafMobius.eval LeafMobius.den
    exact (((hCoeffA.comp measurable_fst).mul measurable_snd).add
      (hCoeffB.comp measurable_fst)).div (((hCoeffC.comp measurable_fst).mul
        measurable_snd).add (hCoeffD.comp measurable_fst))
  have hR : Measurable (fun p : Ω × ℝ => R p.1 p.2) := by
    unfold R LeafMobius.slope LeafMobius.den
    exact (((hCoeffA.comp measurable_fst).mul (hCoeffD.comp measurable_fst)).sub
      ((hCoeffB.comp measurable_fst).mul (hCoeffC.comp measurable_fst))).div
        ((((hCoeffC.comp measurable_fst).mul measurable_snd).add
          (hCoeffD.comp measurable_fst)).pow_const 2)
  have hFull : ∀ᵐ z ∂μ,ContinuousOn (F z) (Icc 0 1) ∧
      MapsTo (F z) (Icc 0 1) (Icc 0 1) ∧
      (MonotoneOn (F z) (Icc 0 1) ∨ AntitoneOn (F z) (Icc 0 1)) := by
    filter_upwards [hPaths] with z hz
    have h := LeafMobiusRead.angleReady (T z) hz.1 hz.2.1 hz.2.2
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine pathHellinger_randomEndpoints hF hX hY hInputs (hFull.mono fun z h => h.2) ?_
  refine pathHellinger_nearEndpoints hF (hFull.mono fun z h => ⟨h.1,h.2.1⟩)
    (fun a b ha hab hb => ?_)
  have hIn (t : ℝ) (ht : t∈Icc a b) : angleField t∈Ioo 0 1 :=
    angleField_mem_Ioo ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hPath : ∀ᵐ z ∂μ,
      F z (angleField a)=F z (angleField b) ∨
      ((∀ t∈Icc a b,HasDerivAt (F z) (R z (angleField t)) (angleField t)) ∧
       (∀ t∈Icc a b,F z (angleField t)∈Ioo 0 1) ∧
       ContinuousOn (fun t => R z (angleField t)) (Icc a b)) := by
    filter_upwards [hPaths] with z hz
    have h := (LeafMobiusRead.angleReady (T z) hz.1 hz.2.1 hz.2.2).2.2.2
    rcases h with h|⟨hY,hC⟩
    · exact Or.inl ((h _ (Ioo_subset_Icc_self (hIn a ⟨le_rfl,hab.le⟩))).trans
        (h _ (Ioo_subset_Icc_self (hIn b ⟨hab.le,le_rfl⟩))).symm)
    · refine Or.inr ⟨fun t ht => LeafMobiusRead.derivative_eval _ _
        (hz.1 _ (Ioo_subset_Icc_self (hIn t ht))).ne',fun t ht => hY _ (hIn t ht),?_⟩
      have hA : Continuous angleField := by unfold angleField; fun_prop
      exact hC.comp hA.continuousOn (fun t ht => Ioo_subset_Icc_self (hIn t ht))
  refine (pathHellinger_angle hab ha hb hη hB hF hR hPath hCharge).2.trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hab.le) (by linarith) 2)
    (mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _))) hB)

#print axioms mobiusPathHellinger
end Response.SATModel.ReverseReport

