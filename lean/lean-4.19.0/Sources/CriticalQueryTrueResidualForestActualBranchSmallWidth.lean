module

public import CriticalQueryTrueResidualForestActualBranchSupPick
public import CriticalQueryTrueResidualForestActualOriginalSize
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

/-- A polynomial bound on width makes the finite branch sup condition
directly checkable, including the quadratic balance at the prescribed T. -/
theorem forest_branch_smallness_from_width (w j : ℕ) (σ : ℝ)
    (hw : 1≤w) (hσ : 0≤σ) :
    let Z := (w:ℝ)*σ
    let η := Z+Real.exp Z*Z^2
    let F := ∑ i∈range (j+1),(2:ℝ)^i*(w:ℝ)^i
    let T := η+(w:ℝ)*(8*F*η)
    let C := 1+8*((j:ℝ)+1)*(2:ℝ)^j
    128*C^2*(w:ℝ)^(2*j+3)*σ≤1 →
    Z≤1/4 ∧ T≤1/64 ∧ 40*T^2≤η := by
  dsimp only
  intro h
  let Z := (w:ℝ)*σ
  let η := Z+Real.exp Z*Z^2
  let F := ∑ i∈range (j+1),(2:ℝ)^i*(w:ℝ)^i
  let T := η+(w:ℝ)*(8*F*η)
  let C := 1+8*((j:ℝ)+1)*(2:ℝ)^j
  have hw1 : 1≤(w:ℝ) := by exact_mod_cast hw
  have hw0 : 0≤(w:ℝ) := Nat.cast_nonneg _
  have hC1 : 1≤C := by
    unfold C
    have ht : 0≤8*((j:ℝ)+1)*(2:ℝ)^j := by positivity
    linarith only [ht]
  have hJ1 : (w:ℝ)≤(w:ℝ)^(2*j+3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hw1 (show 1≤2*j+3 by omega)
  have hC2 : 1≤C^2 := one_le_pow₀ hC1
  have hA := mul_le_mul_of_nonneg_right
    (mul_le_mul hC2 hJ1 hw0 (by positivity : 0≤C^2)) (by positivity : 0≤128*σ)
  have h128 : 128*Z≤1 := by
    unfold Z
    change 128*C^2*(w:ℝ)^(2*j+3)*σ≤1 at h
    nlinarith only [hA,h]
  have hZ : Z≤1/4 := by linarith only [h128]
  have hZ0 : 0≤Z := by unfold Z; positivity
  have he1 : Real.exp Z≤3 := (Real.exp_le_exp.mpr (by linarith only [hZ] : Z≤1)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hη0 : 0≤η := by unfold η; positivity
  have hη : η≤2*Z := by
    have ht := mul_le_mul_of_nonneg_right he1 (sq_nonneg Z)
    unfold η
    nlinarith only [ht,mul_le_mul_of_nonneg_right hZ hZ0,hZ0]
  have hF : F≤((j:ℝ)+1)*(2:ℝ)^j*(w:ℝ)^j := by
    unfold F
    have hu (i : ℕ) (hi : i∈range (j+1)) :
        (2:ℝ)^i*(w:ℝ)^i≤(2:ℝ)^j*(w:ℝ)^j := by
      have hij := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hij)
        (pow_le_pow_right₀ hw1 hij) (by positivity) (by positivity)
    refine (sum_le_sum hu).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  let A := C*(w:ℝ)^(j+1)
  have hA1 : 1≤A := by unfold A; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hw1)
  have hY : 1+8*(w:ℝ)*F≤A := by
    have hm := mul_le_mul_of_nonneg_left hF (show 0≤8*(w:ℝ) by positivity)
    unfold A C
    rw [pow_succ]
    nlinarith only [hm,one_le_pow₀ hw1 (n:=j+1),
      show (w:ℝ)^(j+1)=(w:ℝ)^j*w by rw [pow_succ]]
  have hT : T≤A*η := by
    unfold T
    have hh := mul_le_mul_of_nonneg_right hY hη0
    nlinarith only [hh]
  have hT0 : 0≤T := by unfold T F; positivity
  have hh : 128*A^2*Z≤1 := by
    unfold A Z
    rw [mul_pow,←pow_mul]
    have hs : (j+1)*2+1=2*j+3 := by omega
    rw [show 128*(C^2*(w:ℝ)^((j+1)*2))*((w:ℝ)*σ)=
      128*C^2*((w:ℝ)^((j+1)*2)*(w:ℝ))*σ by ring,←pow_succ,hs]
    exact h
  have hh' : 64*A^2*η≤1 := by
    have hs := mul_le_mul_of_nonneg_left hη (show 0≤64*A^2 by positivity)
    nlinarith only [hs,hh]
  change Z≤1/4 ∧ T≤1/64 ∧ 40*T^2≤η
  refine ⟨hZ,?_,?_⟩
  · have hs := mul_le_mul_of_nonneg_right hA1 (show 0≤A*η by positivity)
    refine hT.trans ?_
    calc
      A*η = 1*(A*η) := by ring
      _ ≤ A*(A*η) := hs
      _ = A^2*η := by ring
      _ ≤ 1/64 := (le_div_iff₀ (by norm_num : (0:ℝ)<64)).mpr (by rw [mul_comm (A^2*η),←mul_assoc]; exact hh')
  · have hs := pow_le_pow_left₀ hT0 hT 2
    have hh'' := mul_le_mul_of_nonneg_right hh' hη0
    nlinarith only [hs,hh'',sq_nonneg T]
    
#print axioms forest_branch_smallness_from_width
end
end JSP960.CriticalQuery.Predictable

