module

public import SATEnergyStarTable
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem on_star_layer {P : WholeStar → Prop} (hz : ∀ᵐ p ∂wholeStarLaw,P p) (m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n,P (pairStar x) := by
  obtain ⟨S,hS,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hz)
  have hh := star_layers (measurable_const.indicator hm :
    Measurable (S.indicator (fun _ => (1:ℝ≥0∞))))
  rw [lintegral_indicator hm,setLIntegral_one,hn,eq_comm,(_root_.tsum_eq_zero_iff (α := ENNReal))] at hh
  have ht := (mul_eq_zero.mp (hh m)).resolve_left (arm_pos m).ne'
  have hw := (mul_eq_zero.mp ((_root_.tsum_eq_zero_iff (α := ENNReal)).mp ht n)).resolve_left (arm_pos n).ne'
  have hp : Measurable (pairStar (m:=m) (n:=n)) :=
    (measurable_sigma_mk_of m).prodMap (measurable_sigma_mk_of n)
  change (∫⁻ x,(pairStar ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) x ∂pairLaw m n) = 0 at hw
  rw [lintegral_indicator (hm.preimage hp),setLIntegral_one] at hw
  exact ae_iff.mpr (measure_mono_null (fun x hx => @hS (pairStar x) hx) hw)


theorem live_words (d : ℕ) (s : Bool) :
    ∀ᵐ w ∂(nativeLiteralWordSides d).law s,
       raw d s (wordTicket s w) w.2 ≠ 0 := by
  let μ := (nativeLiteralWordSides d).law s
  have hh (w : Written d) : ∀ᵐ u ∂μ, u = w → μ {w} ≠ 0 := by
    by_cases h : μ {w} = 0
    · exact ae_iff.mpr (measure_mono_null (fun u hu => by by_contra hn;exact hu (fun he => (hn he).elim)) h)
    · exact ae_of_all _ fun _ _ => h
  filter_upwards [ae_all_iff.mpr hh] with w hw
  apply ENNReal.toReal_ne_zero.mpr
  refine ⟨?_,native_word_lt d s _ _⟩
  unfold wordRate wordTicket
  simp only [↓reduceIte]
  exact hw w rfl

theorem v_live (d m n : ℕ) :
    ∀ᵐ x ∂pairLaw m n, ∀ᵐ r ∂rootedVariableMarkedKernel (pairStar x),
      raw d false (armTicket m n) (actualVariableSignedWord d (pairStar x,r)).2 ≠ 0 := by
  have h := live_words d false
  change ∀ᵐ w ∂actualVariableSignedWordLaw d, _ at h
  have hp := ae_of_ae_map (actualVariableSignedWord_measurable d).aemeasurable h
  have hv : ∀ᵐ p ∂wholeStarLaw, ∀ᵐ r ∂rootedVariableMarkedKernel p,
      raw d false (wordTicket false (actualVariableSignedWord d (p,r)))
        (actualVariableSignedWord d (p,r)).2 ≠ 0 := Measure.ae_ae_of_ae_compProd hp
  filter_upwards [on_star_layer hv m n] with x hx
  filter_upwards [hx] with r hr
  have he := pairTicket (d:=d) x r
  have ht : publicSigns false (actualVariableSignedWord d (pairStar x,r)) = (armTicket m n).2 := by
    exact eq_of_heq (Sigma.mk.inj he).2
  exact (congrArg (fun signs : Fin (n+m) → Bool =>
    raw d false ⟨n+m,signs⟩ (actualVariableSignedWord d (pairStar x,r)).2 ≠ 0) ht).mp hr

theorem c_live (d : ℕ) :
    ∀ᵐ x ∂groundC, ∀ᵐ r ∂clauseLegalMeasure (tripleC x),
      raw d true clauseStamp (actualClauseSignedWord d (insideC x r)).2 ≠ 0 := by
  have h := live_words d true
  change ∀ᵐ w ∂actualClauseSignedWordLaw d, _ at h
  rw [actualClauseSignedWordLaw,ae_iff,_root_.smul_apply,smul_eq_mul] at h
  have hh₁ := ae_iff.mpr ((mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne')
  let P := fun w => raw d true clauseStamp (actualClauseSignedWord d w).2 ≠ 0
  have hp : ∀ᵐ w ∂actualClauseSignedWordBase, P w :=
    ae_of_ae_map (actualClauseSignedWord_measurable d).aemeasurable hh₁
  have hh : ∀ᵐ s ∂signsC, ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,P ((p,r),s) := by
    have hs : ∀ᵐ z ∂signsC.prod rootedClauseWarningLaw, P z.swap :=
      (Measure.measurePreserving_swap (μ:=signsC) (ν:=rootedClauseWarningLaw)).quasiMeasurePreserving.ae hp
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with s hs
    exact Measure.ae_ae_of_ae_compProd hs
  let pass := fun s => ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,P ((p,r),s)
  have hb (s) : ∀ᵐ p ∂clauseBareLaw, pass s → ∀ᵐ r ∂clauseLegalMeasure p,P ((p,r),s) := by
    by_cases ht : pass s
    · filter_upwards [show ∀ᵐ p ∂clauseBareLaw, _ from ht] with p hi using fun _ => hi
    · exact ae_of_all _ fun _ h' => (ht h').elim
  have hs : ∀ᵐ z ∂clauseBareLaw.prod signsC, ∀ᵐ r ∂clauseLegalMeasure z.1,P ((z.1,r),z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr hb),
      Measure.quasiMeasurePreserving_snd.ae hh] with z hz he using hz _ he
  exact unfold_c.quasiMeasurePreserving.ae hs

#print axioms v_live
#print axioms c_live
end Response.SATModel.ReverseReport.Cavity
