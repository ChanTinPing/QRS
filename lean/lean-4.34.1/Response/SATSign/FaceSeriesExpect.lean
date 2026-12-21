module

public import Response.SATSign.FaceSeriesEval
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

theorem rowEval_inner_seed (v z : ℝ) :
    Summable (fun i=>|realInitialCoeffInner v i|) ∧ rowEval z (realInitialCoeffInner v)=1-v*z := by
  have hf (i : ℕ) (hi : i∉range 2) : realInitialCoeffInner v i=0 := by
    have h : 2 ≤ i := not_lt.mp (by simpa using hi)
    simp [realInitialCoeffInner,show i≠0 by omega,show i≠1 by omega]
  refine ⟨?_,?_⟩
  · apply summable_of_ne_finset_zero (s:=range 2)
    intro i hi
    rw [hf i hi,abs_zero]
  unfold rowEval
  rw [tsum_eq_sum (s:=range 2) (fun i hi=>by simp [hf i hi]),sum_range_succ,sum_range_one]
  simp [realInitialCoeffInner]
  ring

theorem rowEval_outer_seed {v z : ℝ} (hv : 0≤v) (hv' : v<1) (hz : 0≤z) (hz' : z≤1) :
    Summable (fun i=>|(v:ℝ)^i|) ∧ rowEval z (fun i=>v^i)=1/(1-v*z) := by
  refine ⟨?_,?_⟩
  · simpa [abs_of_nonneg (pow_nonneg hv _)] using summable_geometric_of_lt_one hv hv'
  · unfold rowEval
    simp_rw [← mul_pow]
    simpa only [one_div] using tsum_geometric_of_lt_one (mul_nonneg hv hz)
      ((mul_le_of_le_one_right hv hz').trans_lt hv')

theorem rowEval_negative (v z : ℝ) (s t : ℕ) (hv : 0≤v) (hv' : v<1)
    (hz : 0≤z) (hz' : z≤1) :
    let P := realCoeffLayers v (-v) v (realInitialCoeffInner v) s
    let Q := realCoeffLayers v (-v) v (fun i=>v^i) t
    Summable (fun j=>|P j|) ∧ Summable (fun j=>|Q j|) ∧
    rowEval z P=(v*tailRatio v z)^s*(1-v*z) ∧
    rowEval z Q=(v*tailRatio v z)^t/(1-v*z) := by
  have h1 := rowEval_inner_seed v z
  have h2 := rowEval_outer_seed hv hv' hz hz'
  obtain ⟨hP,hPe⟩ := rowEval_layers (p:=v) (q:=-v) hv hv' hz hz' h1.1 s
  obtain ⟨hQ,hQe⟩ := rowEval_layers (p:=v) (q:=-v) hv hv' hz hz' h2.1 t
  have hR : (v+(-v)*z)/(1-v*z)=v*tailRatio v z := by unfold tailRatio; ring
  exact ⟨hP,hQ,by rwa [hR,h1.2] at hPe,by rwa [hR,h2.2,mul_one_div] at hQe⟩

theorem rowEval_absSummable {z : ℝ} (hz : 0≤z) (hz' : z≤1) {x : ℕ→ℝ}
    (hx : Summable (fun i=>|x i|)) : Summable (fun j=>‖x j*z^j‖) := by
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_) hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz hz')

theorem rowEval_integral_mat {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (f g : α→ℝ) (a b : ℕ→ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ᵐ i ∂μ,f i∈Icc (0:ℝ) 1) (hG : ∀ᵐ i ∂μ,g i∈Icc (0:ℝ) 1)
    (ha : Summable (fun i=>|a i|)) (hb : Summable (fun i=>|b i|)) :
    (∫ i,rowEval (f i) a*rowEval (g i) b ∂μ)=
       ∑' p : ℕ×ℕ,a p.1*b p.2*(∫ i,(f i)^p.1*(g i)^p.2 ∂μ) := by
  let F := fun (p : ℕ×ℕ) i=>(a p.1*(f i)^p.1)*(b p.2*(g i)^p.2)
  have hMeas (p : ℕ×ℕ) : Measurable (F p) := by unfold F; fun_prop
  have hDom (p : ℕ×ℕ) : ∀ᵐ i ∂μ,‖F p i‖≤|a p.1*b p.2| := by
    filter_upwards [hF,hG] with i hi hj
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (pow_nonneg hi.1 _),abs_of_nonneg (pow_nonneg hj.1 _)]
    exact mul_le_mul
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hi.1 hi.2))
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hj.1 hj.2))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hj.1 _)) (abs_nonneg _)
  have hI (p : ℕ×ℕ) : Integrable (F p) μ :=
    (integrable_const (|a p.1*b p.2|)).mono' (hMeas p).aestronglyMeasurable (by simpa using hDom p)
  have hS : Summable (fun p : ℕ×ℕ=>∫ i,‖F p i‖ ∂μ) := by
    have h := ha.mul_of_nonneg hb (fun _=>abs_nonneg _) (fun _=>abs_nonneg _)
    have hh : Summable (fun p : ℕ×ℕ=>|a p.1*b p.2|) := by simpa only [abs_mul] using h
    apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hh
    intro p
    have hD := integral_mono_ae (hI p).norm (integrable_const (|a p.1*b p.2|)) (hDom p)
    simpa only [integral_const,probReal_univ,one_smul] using hD
  have hEq := integral_tsum_of_summable_integral_norm hI hS
  have hL : (∫ i,rowEval (f i) a*rowEval (g i) b ∂μ)=(∫ i,∑' p : ℕ×ℕ,F p i ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hF,hG] with i hi hj
    exact tsum_mul_tsum_of_summable_norm (rowEval_absSummable hi.1 hi.2 ha) (rowEval_absSummable hj.1 hj.2 hb)
  rw [hL,← hEq]
  apply tsum_congr
  intro p
  unfold F
  simp_rw [show ∀ i, a p.1*(f i)^p.1*(b p.2*(g i)^p.2)=
      (a p.1*b p.2)*((f i)^p.1*(g i)^p.2) by intro i; ring]
  rw [integral_const_mul]

end Response.SATSign
