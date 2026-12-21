module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPrivateRatioBand
public import TrueFourCycleEffectiveShortOccupiedSpokeNative
public import TrueFourCycleEffectivePhysicalStarGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Coarse physical finite norms for the centre kernels. They are
used exclusively to pay the super-polynomial signed-series tail.
Neither short repeats nor the main signed error use these n³ caps. -/
theorem effective_proxy_signed_actual_centre_caps
    {g : Graph} {D S : ℝ} (hD : 1≤D) (n : ℕ) (hn : 1≤n)
    (hS : S≤Real.log (n:ℝ))
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hBand : ∀ e z,θ e z∈Icc (1/2:ℝ) 2)
    (hm : ∀ e z,z∈Icc 0 S→Real.exp (-z)*θ e z∈Icc (0:ℝ) 1)
    (u : GraphVertex g) :
    let I := effectivePhysicalSpoke g u
    let R := effectiveNativeRimMatrix g u D θ
    let F := fun t : ℝ=>Real.exp t • R t
    let H := effectiveNormalizedSpokeCentre R (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
    Continuous F ∧ Continuous H ∧
    (∀ z∈Icc (0:ℝ) S,‖effectiveMatrixCLM (I:=I) (F z)‖≤32*(n:ℝ)^3) ∧
    ∀ z∈Icc (0:ℝ) S ×ˢ Icc 0 S,‖effectiveMatrixCLM (I:=I) (H z)‖≤32*(n:ℝ)^3 := by
  intro I R F H
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn₁
  have hCard : (Fintype.card I:ℝ)≤n := by
    exact_mod_cast effective_physical_spoke_card_le n g u hSort hBound
  have hRc : Continuous R := effective_native_rim_matrix_continuous g u D θ hθ
  have hFc : Continuous F := Real.continuous_exp.smul hRc
  have hHc : Continuous H := effective_normalized_spoke_centre_continuous R _ hRc
    (fun x=>(Real.continuous_exp.comp continuous_neg).mul (hθ x.val))
  have hR (z : ℝ) (x y : I) : |R z x y|≤2 :=
    (effective_native_rim_entry_absolute g u hD₀ θ z (fun e=>hBand e z) x y).trans
      (div_le_self (by norm_num) hD)
  have hRow (z : ℝ) (x : I) : rowAbs (R z) x≤2*n := by
    unfold rowAbs
    calc
      _ ≤ ∑ _ : I,(2:ℝ) := sum_le_sum fun y _=>hR z x y
      _ = 2*(Fintype.card I:ℝ) := by simp only [sum_const,card_univ,nsmul_eq_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCard (by norm_num)
  have hCol (z : ℝ) (y : I) : columnAbs (R z) y≤2*n := by
    unfold columnAbs
    calc
      _ ≤ ∑ _ : I,(2:ℝ) := sum_le_sum fun x _=>hR z x y
      _ = 2*(Fintype.card I:ℝ) := by simp only [sum_const,card_univ,nsmul_eq_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCard (by norm_num)
  have hC := effective_proxy_signed_centre_norm_bounds R (fun x=>fun z=>Real.exp (-z)*θ x.val z)
    (A:=2*n) (B:=2) (by positivity) (by norm_num)
    hRow hCol (fun e z hz=>hm e.val z hz) (fun e z _=>by
      dsimp only
      rw [mul_comm (Real.exp (-z))]
      exact mul_le_mul_of_nonneg_right (hBand e.val z).2 (Real.exp_nonneg _))
  have hExp : Real.exp S≤n := by
    exact (Real.exp_le_exp.mpr hS).trans_eq (Real.exp_log hn₀)
  refine ⟨hFc,hHc,?_,?_⟩
  · intro z hz
    refine (hC.1 z hz).trans ((mul_le_mul_of_nonneg_left hExp (show 0≤2*(n:ℝ) by positivity)).trans ?_)
    have HH := mul_nonneg (show 0≤(n:ℝ)^2 by positivity) (show 0≤(n:ℝ)-1 by linarith)
    nlinarith only [HH,sq_nonneg (n:ℝ)]
  · intro z hz
    refine (hC.2 z hz).trans ((mul_le_mul_of_nonneg_left hExp
      (show 0≤(2*(n:ℝ))^2*2 by positivity)).trans ?_)
    nlinarith only [show 0≤(n:ℝ)^3 by positivity]

#print axioms effective_proxy_signed_actual_centre_caps
end
end JSP960.TrueFourCycle
