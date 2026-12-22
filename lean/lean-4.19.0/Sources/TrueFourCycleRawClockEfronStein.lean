module

public import TrueFourCycleCovarianceTelescope
public import TrueFourCycleHostEdits
@[expose] public section

/-! Efron--Stein on the very same continuous raw-priority tape.
The second half of each signed covariance pivot is brought to the
first by a deterministic coordinate permutation that fixes the pivot.
No independence of the corresponding graph cascades is asserted. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators
noncomputable section

def tailReplicaSwap {d : ℕ} (i : Fin d) : Equiv.Perm (Fin d × Bool) where
  toFun q := (q.1,if i < q.1 then !q.2 else q.2)
  invFun q := (q.1,if i < q.1 then !q.2 else q.2)
  left_inv := by
    rintro ⟨j,b⟩
    by_cases h : i<j <;> simp [h]
  right_inv := by
    rintro ⟨j,b⟩
    by_cases h : i<j <;> simp [h]

def tailReplicaTape {d : ℕ} (i : Fin d) : RawTwoTape d ≃ᵐ RawTwoTape d :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ) (tailReplicaSwap i)).symm

theorem tailReplicaTape_apply {d : ℕ} (i : Fin d) (x : RawTwoTape d) (q : Fin d × Bool) :
    tailReplicaTape i x q = x (tailReplicaSwap i q) := rfl

theorem tail_replica_preserving {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : Fin d) :
    MeasurePreserving (tailReplicaTape i) (PriorityClockLaw.clockMeasure μ)
      (PriorityClockLaw.clockMeasure μ) :=
  MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ)
      (tailReplicaSwap i)) (PriorityClockLaw.exchangeable μ (tailReplicaSwap i))

theorem pivotDiff_eq_tailReplica_leftDiff {d : ℕ} (i : Fin d)
    (F : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) :
    pivotDiff i F x = leftDiff i F (tailReplicaTape i x) := by
  unfold pivotDiff leftDiff
  congr 1
  · apply congrArg F
    funext j
    unfold hybrid
    rw [ite_eq_left j.isLt,tailReplicaTape_apply]
    change x (j,if j.val < i.val+1 then false else true) =
      x (j,if i < j then true else false)
    by_cases h : i<j
    · have h' : ¬ (j.val < i.val+1) := by change i.val < j.val at h; omega
      simp [h,h']
    · have h' : j.val < i.val+1 := by change ¬ (i.val < j.val) at h; omega
      simp [h,h']
  · apply congrArg F
    funext j
    unfold hybrid
    rw [ite_eq_left j.isLt,pointSwap_apply,tailReplicaTape_apply]
    by_cases h : j=i
    · subst j
      simp [pointSwapIndex,tailReplicaSwap]
    · rw [pointSwapIndex, Equiv.swap_apply_of_ne_of_ne
        (fun h' => h (congrArg Prod.fst h')) (fun h' => h (congrArg Prod.fst h'))]
      change x (j,if j.val < i.val then false else true) =
        x (j,if i < j then true else false)
      by_cases h' : i<j
      · have h'' : ¬ (j.val < i.val) := by change i.val < j.val at h'; omega
        have hh : ¬ (j < i) := h''
        simp [h',hh]
      · have he : j.val ≠ i.val := fun e => h (Fin.ext e)
        have h'' : j.val < i.val := by change ¬ (i.val < j.val) at h'; omega
        have hh : j < i := h''
        simp [h',hh]

theorem rootCov_efronStein {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ x, |F x|≤A) :
    rootCov μ F F ≤ (1/2:ℝ)*∑ i : Fin d,
      ∫ x,(leftDiff i F x)^2 ∂(PriorityClockLaw.clockMeasure μ) := by
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  rw [rootCov_eq_pivots μ F F hF hF hA hBound hBound]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  let f := leftDiff i F
  let g := pivotDiff i F
  have hMi : Measurable f := leftDiff_measurable i hF
  have hMj : Measurable g := pivotDiff_measurable i hF
  have hFi : ∀ x, |f x|≤2*A := leftDiff_bound hBound i
  have hGj : ∀ x, |g x|≤2*A := pivotDiff_bound hBound i
  have hSq (h : RawTwoTape d → ℝ) (hh : Measurable h) (hH : ∀ x,|h x|≤2*A) :
      Integrable (fun x => (h x)^2) ν := by
    apply integrate_bounded_real ν (hh.pow_const 2) ((2*A)^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hH x) 2
  have hProd : Integrable (fun x => f x*g x) ν := by
    apply integrate_bounded_real ν (hMi.mul hMj) ((2*A)^2)
    intro x
    rw [Pi.mul_apply,abs_mul,pow_two]
    exact mul_le_mul (hFi x) (hGj x) (abs_nonneg _) (by positivity)
  have hEqual : (∫ x,(g x)^2 ∂ν)=(∫ x,(f x)^2 ∂ν) := by
    have he := (tail_replica_preserving μ i).integral_comp
      (tailReplicaTape i).measurableEmbedding (fun x => (f x)^2)
    change (∫ x,(f (tailReplicaTape i x))^2 ∂ν)=(∫ x,(f x)^2 ∂ν) at he
    simpa only [f,←pivotDiff_eq_tailReplica_leftDiff,g] using he
  change (∫ x,f x*g x ∂ν) ≤ (∫ x,(f x)^2 ∂ν)
  calc
    _ ≤ ∫ x,((f x)^2+(g x)^2)/2 ∂ν :=
      integral_mono hProd (((hSq f hMi hFi).add (hSq g hMj hGj)).div_const 2)
        (fun x => by nlinarith only [sq_nonneg (f x-g x)])
    _ = _ := by
      rw [integral_div,integral_add (hSq f hMi hFi) (hSq g hMj hGj),hEqual]
      ring

theorem clock_centered_square_eq_cov {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) {A : ℝ}
    (hBound : ∀ x, |F x|≤A) :
    (∫ x,(F x-rootMean μ F)^2 ∂(PriorityClockLaw.clockMeasure μ)) = rootCov μ F F := by
  let ν : Measure (Fin d → ℝ) := PriorityClockLaw.clockMeasure μ
  let : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let c := rootMean μ F
  have hFInt := integrate_bounded_real ν hF A hBound
  have hSq : Integrable (fun x => (F x)^2) ν := by
    apply integrate_bounded_real ν (hF.pow_const 2) (A^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBound x) 2
  have hMF : Integrable (fun x => 2*c*F x) ν := hFInt.const_mul (2*c)
  change (∫ x,(F x-c)^2 ∂ν)=_
  simp_rw [show ∀ x,(F x-c)^2 = (F x)^2-2*c*F x+c^2 by intro x; ring]
  have hSub := integral_sub hSq hMF
  have hAdd := integral_add (hSq.sub hMF) (integrable_const (μ:=ν) (c^2))
  change (∫ x,(F x)^2-2*c*F x+c^2 ∂ν) =
    (∫ x,(F x)^2-2*c*F x ∂ν)+(∫ _ : Fin d → ℝ,c^2 ∂ν) at hAdd
  rw [hAdd,hSub,integral_const_mul,integral_const]
  simp only [probReal_univ,rootCov,rootMean,c,ν]
  simp_rw [pow_two]
  ring

theorem clockVariance_efronStein {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ x, |F x|≤A) :
    (∫ x,(F x-rootMean μ F)^2 ∂(PriorityClockLaw.clockMeasure μ))≤
      (1/2:ℝ)*∑ i : Fin d,
        ∫ x,(leftDiff i F x)^2 ∂(PriorityClockLaw.clockMeasure μ) := by
  rw [clock_centered_square_eq_cov μ F hF hBound]
  exact rootCov_efronStein μ F hF hA hBound

end
end JSP960.TrueFourCycle

