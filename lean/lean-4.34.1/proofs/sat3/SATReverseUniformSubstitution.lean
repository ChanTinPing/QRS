module

public import SATReverseChildrenSubstitution
@[expose] public section

/-! The regenerated equation holds with an arbitrarily small error,
uniformly over the fixed laws and using the same blind experiment K
on both sides and at every entering label. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

theorem payAt_real (P Q : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)) :
    payAt P Q = massFactor * ENNReal.ofReal
      (∫ a,jointEventTV (P a : Measure (Output d)) (Q a : Measure (Output d)) ∂signedActualEdgeLaw d) := by
  let g := fun a=>jointEventTV (P a : Measure (Output d)) (Q a : Measure (Output d))
  have hg : Integrable g (signedActualEdgeLaw d) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun a=>by rw [Real.norm_of_nonneg (jointEventTV_nonneg ..)];exact jointEventTV_le_one ..)
  rw [payAt,realSignedSocketIntensity,lintegral_smul_measure,smul_eq_mul,
    ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun a=>jointEventTV_nonneg ..)]
  rfl

theorem payAt_reverse (P Q : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)) :
    payAt P Q ≤ payAt Q P := lintegral_mono fun _=>ENNReal.ofReal_le_ofReal (tv_rev _ _)

theorem payAt_triangle (P Q R : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)) :
    payAt P R ≤ payAt P Q + payAt Q R := by
  unfold payAt
  rw [← lintegral_add_left (measurable_of_countable _)]
  exact lintegral_mono (fun a=>localTV_triangle (P a) (Q a) (R a))

theorem FullReader.whole_regeneration (E : FullReader Γ) (K : HalfReader d)
    (h : CountableFixed d Γ) (s : Bool) (D : ℕ) :
    payAt (K s) (E.regenerate K s) ≤
      payAt (h.reply s) (K s) +
        (rootTail s D + D * payAt (h.reply (!s)) (K (!s))) +
      payAt (E.substitute K s) (E.regenerate K s) := by
  refine (payAt_triangle _ (E.substitute K s) _).trans (add_le_add ?_ le_rfl)
  exact (payAt_triangle _ (h.reply s) _).trans
    (add_le_add (payAt_reverse ..) (E.substitution_paid K h s D))

theorem paired_tolerance {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (D : ℕ) (δ : ℝ), 0 < δ ∧ massFactor * ENNReal.ofReal δ ≤ ε ∧
      ∀ s,massFactor * ENNReal.ofReal δ +
        (rootTail s D + D * (massFactor * ENNReal.ofReal δ)) +
        massFactor * ENNReal.ofReal δ ≤ ε := by
  have hp : ∀ᶠ D : ℕ in atTop,∀ s,rootTail s D < ε :=
    eventually_all.mpr fun s=>(rootTail_vanish s).eventually (gt_mem_nhds hε)
  obtain ⟨D,hD⟩ := hp.exists
  let f := fun δ : ℝ=>massFactor * ENNReal.ofReal δ
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hu : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
    have ht : massFactor ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    simpa only [f,mul_zero] using ENNReal.Tendsto.const_mul (a:=massFactor) hu (Or.inr ht)
  have hc := ENNReal.Tendsto.const_mul (a:=(D:ℝ≥0∞)) hf (Or.inr (by simp))
  have hr : ∀ᶠ δ : ℝ in 𝓝[>] 0,∀ s, f δ + (rootTail s D + D * f δ) + f δ ≤ ε := by
    refine eventually_all.mpr fun s=>?_
    have ht := (hf.add ((tendsto_const_nhds (x:=rootTail s D)).add hc)).add hf
    simp only [mul_zero,add_zero,zero_add] at ht
    exact (ht.eventually (gt_mem_nhds (hD s))).mono fun _ h=>le_of_lt h
  have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h1,h2⟩ := (h0.and ((hf.eventually (gt_mem_nhds hε)).and hr)).exists
  exact ⟨D,δ,hδ,le_of_lt h1,h2⟩

theorem CountableFixed.paired_regeneration {ε : ℝ≥0∞} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ) (E : FullReader Δ),
      ∃ K : HalfReader n, BitBlind K ∧ ∀ s,
        payAt (h.reply s) (K s) ≤ ε ∧ payAt (K s) (E.regenerate K s) ≤ ε := by
  obtain ⟨D,δ,hδ,h1,h2⟩ := paired_tolerance hε
  filter_upwards [CountableFixed.small_blind hδ,small_signed_KL (untiltedBound_vanish false) hδ,
    small_signed_KL (untiltedBound_vanish true) hδ] with n hn hf ht Δ h E
  obtain ⟨K,hK,hc⟩ := hn Δ h
  have hp (s : Bool) : payAt (h.reply s) (K s) ≤ massFactor * ENNReal.ofReal δ := by
    rw [payAt_real]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hc s)) _
  have hm (s : Bool) : payAt (E.substitute K s) (E.regenerate K s) ≤ massFactor * ENNReal.ofReal δ := by
    rw [payAt_real]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    cases s
    · exact hf _ _ (E.regenerate_charge K false)
    · exact ht _ _ (E.regenerate_charge K true)
  refine ⟨K,hK,fun s=>⟨(hp s).trans h1,?_⟩⟩
  exact (E.whole_regeneration K h s D).trans ((add_le_add
    (add_le_add (hp s) (add_le_add le_rfl (mul_le_mul_right (hp (!s)) _))) (hm s)).trans (h2 s))

#print axioms CountableFixed.paired_regeneration
end Response.SATModel.ReverseReport
