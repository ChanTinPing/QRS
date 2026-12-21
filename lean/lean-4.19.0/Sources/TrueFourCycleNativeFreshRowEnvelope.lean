module

public import TrueFourCycleNativeFreshRowCalibration
public import TrueFourCycleNativeMeasuredOrderPayment
@[expose] public section

/-! A row with at most K retained competitors removed still
has mass at most a constant (depending only on K) times the
physical Q² kernel. This is sufficient for the exponential-length
code sum and the joint old/fresh time factorial. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {B : ℕ}

theorem paid_window_small_on_unit {D s : ℝ} (hD : 1024≤D) (hs : s∈Icc (0:ℝ) 1) :
    0≤paidWindowMass D s ∧ paidWindowMass D s≤1/8 := by
  have hD0 : 0<D := by linarith
  have hx : 1≤1+2*D*s := by nlinarith [mul_nonneg hD0.le hs.1]
  have hx' : 1+2*D*s≤1+2*D := by nlinarith [mul_nonneg hD0.le (sub_nonneg.mpr hs.2)]
  have hLog := (Real.log_le_log (by linarith : 0<1+2*D*s) hx').trans
    (Real.log_le_rpow_div (show 0≤1+2*D by positivity) (show 0<(1/2:ℝ) by norm_num))
  rw [←Real.sqrt_eq_rpow] at hLog
  have hS : Real.sqrt (1+2*D)≤D/8 := by
    have hSq := Real.sq_sqrt (show 0≤1+2*D by positivity)
    have hDsq : 1+2*D≤(D/8)^2 := by nlinarith [mul_nonneg (show 0≤D-1024 by linarith) hD0.le]
    by_contra! hn
    have hPos := mul_pos (sub_pos.mpr hn) (show 0<Real.sqrt (1+2*D)+D/8 by positivity)
    nlinarith
  constructor
  · exact div_nonneg (Real.log_nonneg hx) (by positivity)
  · unfold paidWindowMass
    apply (div_le_iff₀ (show 0<2*D by positivity)).mpr
    linarith

set_option maxHeartbeats 2300000 in
theorem actual_fresh_paired_row_uniform_envelope
    {J : Type*} [Fintype J]
    (hw : ∀ T∈os.toFinset,Eligible g T) (c : Call Root g os B)
    (e f : CutEdge g) (p : OfferType os) (hne : e≠f)
    (hF : c.focus={e,f}) (hP : c.parent=some p)
    (he : e.val∈faceEdges p.val) (hf : f.val∈faceEdges p.val)
    (k : ℕ) (hCap : c.history.back.length+k≤B)
    (terminal : J→List (OfferType os)) (s D β : ℝ)
    (hD : 1024≤D) (hβ : 0≤β) (hβU : β≤2) (hs : s∈Icc (0:ℝ) 1)
    (hCal : let C := physicalCatalog g os.toFinset hw
      ∀ n∈({k,k+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p t≤β*benchmark D t) :
    firstRowPassMass c (retainedSideCatalog (range terminal) c) k s≤
      ENNReal.ofReal (4*2^(Fintype.card J))*weightENN D s := by
  classical
  have hD0 : 0<D := by linarith
  let v := β^2*paidWindowMass D s
  let w : ℝ≥0∞ := 1-ENNReal.ofReal v
  let M := firstRowPassMass c (retainedSideCatalog (range terminal) c) k s
  have hV := paid_window_small_on_unit hD hs
  have hV0 : 0≤v := mul_nonneg (sq_nonneg _) hV.1
  have hβ2 : β^2≤4 := by nlinarith [mul_nonneg hβ (sub_nonneg.mpr hβU)]
  have hVmax : v≤1/2 := (mul_le_mul hβ2 hV.2 hV.1 (by norm_num : (0:ℝ)≤4)).trans (by norm_num)
  have hWR : (1/2:ℝ)≤w.toReal := by
    unfold w
    rw [ENNReal.toReal_sub_of_le (by simpa using (ENNReal.ofReal_le_ofReal (hVmax.trans (by norm_num : (1/2:ℝ)≤1))))
      ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal hV0]
    linarith
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hM : M≠⊤ := by
    unfold M firstRowPassMass JSP960.PriorityClockLaw.clockMeasure
    exact measure_ne_top _ _
  have hPay := actual_fresh_paired_row_with_bounded_omissions hw c e f p hne hF hP he hf
    k hCap terminal s D β hD0 hβ hs hCal
  change (w^(Fintype.card J)*M).toReal≤β^2*weight D s at hPay
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow] at hPay
  have hScale : (1/2:ℝ)^(Fintype.card J)*M.toReal≤4*weight D s :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hWR _) ENNReal.toReal_nonneg).trans hPay).trans
      (mul_le_mul_of_nonneg_right hβ2 (weight_pos hD0.le hs.1).le)
  have hCell : M.toReal≤(4*2^(Fintype.card J))*weight D s := by
    have hBase := mul_le_mul_of_nonneg_left hScale (show (0:ℝ)≤2^(Fintype.card J) by positivity)
    rw [←mul_assoc,←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul] at hBase
    exact hBase.trans_eq (by ring)
  change M≤_
  rw [←ENNReal.ofReal_toReal hM,weightENN,←ENNReal.ofReal_mul (by positivity : 0≤(4*2^(Fintype.card J):ℝ))]
  exact ENNReal.ofReal_le_ofReal hCell

end
end JSP960.TrueFourCycle

