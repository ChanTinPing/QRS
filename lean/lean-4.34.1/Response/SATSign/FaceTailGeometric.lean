module

public import Response.SATSign.FaceTailIntegral
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

noncomputable def tailPowerMoment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : α→ℝ) (k : ℕ) : ℝ := ∫ i,v i^k ∂μ

noncomputable def tailLossMoment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : α→ℝ) (k : ℕ) : ℝ := ∫ i,v i^k*(1-v i) ∂μ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α→ℝ}

theorem tailPowerMoment_nonneg (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1) (k : ℕ) :
    0≤tailPowerMoment μ v k :=
  integral_nonneg_of_ae (hv.mono fun _ hi=>pow_nonneg hi.1 _)

theorem tailLossMoment_nonneg (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1) (k : ℕ) :
    0≤tailLossMoment μ v k :=
  integral_nonneg_of_ae (hv.mono fun _ hi=>mul_nonneg (pow_nonneg hi.1 _) (sub_nonneg.2 hi.2))

theorem tailLossMoment_int (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) (k : ℕ) :
    Integrable (fun i=>v i^k*(1-v i)) μ := by
  convert (hV k).sub (hV (k+1)) using 1
  funext i
  simp only [Pi.sub_apply,pow_succ]
  ring

theorem tailLossMoment_sub (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) (k : ℕ) :
    tailLossMoment μ v k=tailPowerMoment μ v k-tailPowerMoment μ v (k+1) := by
  unfold tailLossMoment tailPowerMoment
  rw [← integral_sub (hV _) (hV _)]
  apply integral_congr_ae
  filter_upwards [] with i
  simp only [pow_succ]
  ring

theorem tailLossMoment_antitone (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) :
    Antitone (tailLossMoment μ v) := by
  intro a b hab
  exact integral_mono_ae (tailLossMoment_int hV _) (tailLossMoment_int hV _)
    (hv.mono fun _ hi=>mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hi.1 hi.2 hab) (sub_nonneg.2 hi.2))

theorem tailPowerMoment_antitone (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) :
    Antitone (tailPowerMoment μ v) := by
  intro a b hab
  exact integral_mono_ae (hV _) (hV _) (hv.mono fun _ hi=>pow_le_pow_of_le_one hi.1 hi.2 hab)

theorem tailLossMoment_telescope (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) (k n : ℕ) :
    (∑ j∈range n,tailLossMoment μ v (k+j))=
      tailPowerMoment μ v k-tailPowerMoment μ v (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,tailLossMoment_sub hV,show k+(n+1)=k+n+1 by omega]
    ring

theorem tailLossMoment_tail (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) (k : ℕ) :
    Summable (fun j=>tailLossMoment μ v (k+j)) ∧
      (∑' j,tailLossMoment μ v (k+j))≤tailPowerMoment μ v k := by
  have h (n : ℕ) : (∑ j∈range n,tailLossMoment μ v (k+j))≤tailPowerMoment μ v k := by
    rw [tailLossMoment_telescope hV]
    exact sub_le_self _ (tailPowerMoment_nonneg hv _)
  have hs := summable_of_sum_range_le (f:=fun j=>tailLossMoment μ v (k+j))
    (fun j=>tailLossMoment_nonneg hv _) h
  exact ⟨hs,hs.tsum_le_of_sum_range_le h⟩

theorem tailLossMoment_sq_tail (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) {k l : ℕ} (hkl : k≤l) :
    (∑' j,(tailLossMoment μ v (l+j))^2)≤tailLossMoment μ v k*tailPowerMoment μ v k := by
  have hS := tailLossMoment_tail hv hV l
  have ha := tailLossMoment_antitone hv hV
  have h (j : ℕ) : (tailLossMoment μ v (l+j))^2≤tailLossMoment μ v k*tailLossMoment μ v (l+j) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (ha (by omega)) (tailLossMoment_nonneg hv _)
  refine (Summable.tsum_le_tsum h ?_ (hS.1.mul_left _)).trans ?_
  · exact Summable.of_nonneg_of_le (fun _=>sq_nonneg _) h (hS.1.mul_left _)
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hS.2.trans (tailPowerMoment_antitone hv hV hkl))
      (tailLossMoment_nonneg hv _)

theorem tailLossMoment_div_tail (hv : ∀ᵐ i ∂μ,v i∈Icc (0:ℝ) 1)
    (hV : ∀ k : ℕ,Integrable (fun i=>v i^k) μ) {k l₀ l : ℕ}
    (hl₀ : 0<l₀) (hkl : k≤l) :
    (∑' j,tailLossMoment μ v (l+j)/((l₀+j:ℕ):ℝ))≤tailPowerMoment μ v k/(l₀:ℝ) := by
  have hS := tailLossMoment_tail hv hV l
  have h (j : ℕ) : (tailLossMoment μ v (l+j))/((l₀+j:ℕ):ℝ)≤tailLossMoment μ v (l+j)/(l₀:ℝ) :=
    div_le_div_of_nonneg_left (tailLossMoment_nonneg hv _) (by exact_mod_cast hl₀)
      (by exact_mod_cast (Nat.le_add_right l₀ j))
  have hS' := hS.1.div_const (l₀:ℝ)
  refine (Summable.tsum_le_tsum h ?_ hS').trans ?_
  · exact Summable.of_nonneg_of_le (fun j=>div_nonneg (tailLossMoment_nonneg hv _) (by positivity)) h hS'
  · rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (hS.2.trans (tailPowerMoment_antitone hv hV hkl)) (by positivity)

end Response.SATSign
