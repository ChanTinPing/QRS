module

public import SATReverseMeanTV
public import SATReverseSingleSide
public import SATReverseFixedReplyPrice
public import SATReverseEffectiveCost
@[expose] public section

/-! Uniform L¹ error bounds for both replacements. Only one fixed
channel law appears, and the same approximation works for all
measurable tests at the output, including rare conditioning events. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

theorem small_signed_KL {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℕ in atTop,∀ (P Q : SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)),
      (∑' a,(nativeLiteralWordSides d).portMass a * klDiv (P a : Measure (Output d)) (Q a : Measure (Output d))) ≤ B d →
      (∫ a,jointEventTV (P a : Measure (Output d)) (Q a : Measure (Output d)) ∂signedActualEdgeLaw d) ≤ ε := by
  have h1 := ENNReal.Tendsto.const_mul (a:=massFactor⁻¹) hB (Or.inr
    (ENNReal.inv_ne_top.mpr massFactor_ne))
  have h2 := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (1/(ε/2))) h1
    (Or.inr ENNReal.ofReal_ne_top)
  have h3 := (tendsto_const_nhds (x:=ENNReal.ofReal (ε/2))).add h2
  simp only [mul_zero,add_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (show ε/2<ε by linarith)))] with d hd P Q hb
  have hh := signed_mean_bound (fun a=>(P a : Measure (Output d))) (fun a=>(Q a : Measure (Output d)))
    (half_pos hε) hb
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hh.trans (le_of_lt hd))

variable {d : ℕ} {Γ : SignedReports d}

def FullReader.untilted (E : FullReader Γ) (h : CountableFixed d Γ) (s : Bool)
    (a : SignedLiteralEdgeReport d) : ProbabilityMeasure (Output d) :=
  ⟨fromCountable (E.trueRead h s) ∘ₘ effectiveDraw s a,inferInstance⟩

theorem FullReader.untilted_pay (E : FullReader Γ) (h : CountableFixed d Γ) (s : Bool) :
    (∑' a,(nativeLiteralWordSides d).portMass a *
      klDiv (h.reply s a : Measure (Output d)) (E.untilted h s a : Measure (Output d))) ≤ untiltedBound d s := by
  refine le_trans ?_ (effective_pay_sum d s)
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro a
  dsimp only
  by_cases ha : Live a
  · rw [E.fixed_reply h s ha]
    exact mul_le_mul_right (klDiv_comp_right_le _ _ (fromCountable (E.trueRead h s))) _
  · have ha : (nativeLiteralWordSides d).portMass a=0 := not_ne_iff.mp ha
    rw [ha,zero_mul,zero_mul]

theorem FullReader.small_regeneration (s : Bool) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ) (E : FullReader Δ),
      reportError h (E.untilted h) s ≤ ε := by
  filter_upwards [small_signed_KL (untiltedBound_vanish s) hε] with n hn Δ h E
  exact hn _ _ (E.untilted_pay h s)

theorem CountableFixed.small_blind {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ),
      ∃ K : HalfReader n, (∀ s a b,Agrees n s [] a b → K s a=K s b) ∧
        ∀ s,reportError h K s ≤ ε := by
  filter_upwards [small_signed_KL samplerEnvelope_tendsto hε] with n hn Δ h
  choose K eq B using h.blind_price
  exact ⟨K,eq,fun s=>hn _ _ (B s)⟩

#print axioms FullReader.small_regeneration
#print axioms CountableFixed.small_blind
end Response.SATModel.ReverseReport
