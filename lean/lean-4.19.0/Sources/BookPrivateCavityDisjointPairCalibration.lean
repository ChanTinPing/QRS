module

public import BookPrivateCavityLinearDepth
public import BookPrivateCavityDisjointRoot
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathEnvelope
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {E T : Type} [Fintype E] [Fintype T] [DecidableEq T]

theorem root_survive_uniform_calibration (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow,(E × T) → ℝ)) (hM : Tendsto C.depthMap atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) {D r : ℝ} (hD : 0 < D) (hr : r ≤ 1)
    (hWin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖ ≤ r)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |C.survive (extendMap M) e t - benchmark D t| ≤ 2*r*benchmark D t := by
  let s := Real.log (1+2*D*t)/2
  obtain ⟨hs,hT,hQ⟩ := normalizedTime_inverse hD ht
  change s ∈ Icc 0 (normalizedFinalTime D) at hs
  change thinTime D s = t at hT
  change Real.exp (-s) = benchmark D t at hQ
  have hz : |incZ C M D s e| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (incZ C M D s) e).trans (hWin s hs)
  have hq := exp_logRatio C (extendMap M) D e s
    (extendMap_survive_positive C M hM hV hchild e _)
  have hExpand : C.survive (extendMap M) e t = Real.exp (incZ C M D s e) * benchmark D t := by
    have he : Real.exp (incZ C M D s e) = C.survive (extendMap M) e t * Real.exp s := by
      simpa [incZ,hT] using hq
    rw [← hQ, Real.exp_neg, he, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have h := Real.exp_bound (hz.trans hr) (n:=1) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have h' : |Real.exp (incZ C M D s e)-1| ≤ 2*r := by linarith
  rw [hExpand,← sub_one_mul,abs_mul,abs_of_nonneg (benchmark_pos hD.le ht.1).le]
  exact mul_le_mul_of_nonneg_right h' (benchmark_pos hD.le ht.1).le

theorem finite_root_survive_uniform (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow,(E × T) → ℝ)) (hM : Tendsto C.depthMap atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) (n : ℕ) {D r B ε : ℝ} (hD : 0 < D) (hr : r ≤ 1)
    (hB : 0 ≤ B) (hCount : ∀ e, ((C.offers e).card:ℝ) ≤ B)
    (hWin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖ ≤ r)
    (hDepth : 4*Real.exp 1*B ≤ n)
    (hErr : B*(1/2:ℝ)^n ≤ (ε-2*r)*benchmark D 1) (hε : 2*r ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-ε)*benchmark D t ≤ C.survive (C.depthHit n) e t ∧
    C.survive (C.depthHit n) e t ≤ (1+ε)*benchmark D t := by
  have hb := private_tape_truncation_error C M hM hV hB hCount n e ht
  have hpos : 0 ≤ C.survive (C.depthHit n) e t := by
    unfold Catalog.survive
    exact Finset.prod_nonneg (fun a _ => sub_nonneg.mpr ((depthHit_bounds C n e a t ht).2.trans ht.2))
  rw [tape_survival_root C n e t ht, ENNReal.toReal_ofReal hpos] at hb
  have hF : (2*B)^n*t^(n+1)/((n+1).factorial:ℝ) ≤ (1/2:ℝ)^n := by
    have hN := pow_le_one₀ ht.1 ht.2 (n:=n+1)
    have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ (2*B)^n by positivity)
    rw [mul_one] at h
    exact (div_le_div_of_nonneg_right h (by positivity)).trans
      (depthEnvelope_linear B n hB hDepth)
  have bErr := (hb.trans (mul_le_mul (hCount e) hF
    (div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg ht.1 _))
      (Nat.cast_nonneg _)) hB)).trans (hErr.trans
      (mul_le_mul_of_nonneg_left (benchmark_decreasing_to_final hD.le ht) (sub_nonneg.mpr hε)))
  have hRoot := root_survive_uniform_calibration C M hM hV hchild e hD hr hWin ht
  have hTotal : |C.survive (C.depthHit n) e t - benchmark D t| ≤ ε*benchmark D t := by
    calc
      _ = |(C.survive (C.depthHit n) e t-C.survive (extendMap M) e t)+
        (C.survive (extendMap M) e t-benchmark D t)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (ε-2*r)*benchmark D t+2*r*benchmark D t := by
        apply add_le_add _ hRoot
        rw [abs_sub_comm]
        exact bErr
      _ = _ := by ring
  have h := abs_le.mp hTotal
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem disjoint_physical_pair_uniform
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e f : CutEdge g) (hne : e ≠ f)
    (hFocus : c.focus = {e,f}) (hParent : c.parent = none)
    (hSep : Disjoint ((physicalCatalog g os.toFinset hw).offers e)
      ((physicalCatalog g os.toFinset hw).offers f))
    (n : ℕ) (hCap : n = 0 ∨ c.history.back.length + (n-1) ≤ L)
    {D r δ B P ε : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hε : 2*r ≤ ε) (hε1 : ε ≤ 1)
    (hE : ∀ s ∈ Icc 0 (normalizedFinalTime D),
      ‖NormedSpace.exp ((-s) • physicalTransition g os.toFinset hw D)‖ ≤ P)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D ≤ B)
    (hForce : ∀ e, |1-(((physicalCatalog g os.toFinset hw).offers e).card:ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : P*normalizedFinalTime D*
      (δ+B*(3*(8*normalizedFinalTime D/D)+400*r^2))+8*normalizedFinalTime D/D < r)
    (hDepth : 4*Real.exp 1*(B*D) ≤ n)
    (hErr : (B*D)*(1/2:ℝ)^n ≤ (ε-2*r)*benchmark D 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-ε)^2 * weight D t ≤ (callMass c n t).toReal ∧
    (callMass c n t).toReal ≤ (1+ε)^2 * weight D t := by
  let C := physicalCatalog g os.toFinset hw
  have hCard (i : CutEdge g) : ((C.offers i).card:ℝ) ≤ B*D :=
    (div_le_iff₀ hD).mp (hCount i)
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C (B := B*D)
    (mul_nonneg hB hD.le) hCard
  have hchild := cutCatalog_child_nonempty (os.toFinset.attach)
    (physicalFace g os.toFinset hw) (physicalFace_card g os.toFinset hw) hmin
  have hwin (s : ℝ) (hs : s ∈ Icc 0 (normalizedFinalTime D)) : ‖incZ C M D s‖ ≤ r := by
    have hh := true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hchild M hM hV
      hD hr0 hr hδ hB hP hE hCount hForce hSmall s hs
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans hSmall.le)
  have both (i : CutEdge g) := finite_root_survive_uniform C M hM hV hchild i n hD
    (by linarith) (mul_nonneg hB hD.le) hCard hwin hDepth hErr hε ht
  rw [physical_disjoint_pair_exact hw c e f hne hFocus hParent hSep n hCap ht,
    show weight D t = benchmark D t^2 from (benchmark_sq hD.le ht.1).symm,← mul_pow,← mul_pow,pow_two,pow_two]
  have hp := (benchmark_pos hD.le ht.1).le
  have hL : 0 ≤ (1-ε)*benchmark D t := mul_nonneg (sub_nonneg.mpr hε1) hp
  have hU : 0 ≤ (1+ε)*benchmark D t := mul_nonneg (by linarith) hp
  exact ⟨mul_le_mul (both e).1 (both f).1 hL (hL.trans (both e).1),
    mul_le_mul (both e).2 (both f).2 (hL.trans (both f).1) hU⟩

end JSP960.BookPrivateCavity

