module

public import Response.ERLower.SlotMix
public import Response.ERLower.HeadMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! A rare large bare-prior sum is paid after removing the tested
coordinate. Its defect may depend arbitrarily on its own prior. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {X : Type} [Fintype X] {n : ℕ}

theorem exp_chord_unit {u : ℝ} (h₀ : 0≤u) (h₁ : u≤1) :
    exp u≤1+(exp 1-1)*u := by
  have h : exp ((1-u)*(0:ℝ)+u*1) ≤ (1-u)*exp 0+u*exp 1 :=
    convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at h
  linarith only [h]

theorem exp_input_mean (μ : Probe.Law X) (U : X → ℝ) (hu : ∀ x,U x∈Set.Icc (0:ℝ) 1) :
    avg μ (fun x => exp (U x)) ≤ exp ((exp 1-1)*avg μ U) := by
  refine (Probe.mono _ (fun x => exp_chord_unit (hu x).1 (hu x).2)).trans ?_
  simp only [Probe.add,avg_const,Probe.scale]
  simpa only [add_comm] using add_one_le_exp ((exp 1 - 1) * avg μ U)

theorem one_selected_prior_tail (μ : Probe.Law X) (U F : X → ℝ)
    (hu : ∀ x,U x∈Set.Icc (0:ℝ) 1) (hF : ∀ x,0≤F x)
    (i : Fin (n+1)) (T : ℝ) :
    avg (iid μ (Fin (n+1))) (fun x => if T≤∑ j,U (x j) then F (x i) else 0) ≤
      exp (1-T+(n:ℝ)*(exp 1-1)*avg μ U)*avg μ F := by
  let h := fun x : Fin (n+1) → X => F (x i)*(∏ j : Fin n,exp (U (x (i.succAbove j))))
  have hp (x : Fin (n+1) → X) :
      (if T≤∑ j,U (x j) then F (x i) else 0) ≤ exp (1-T)*h x := by
    split
    · rename_i hx
      rw [Fin.sum_univ_succAbove _ i] at hx
      have ht : 0≤1-T+∑ j : Fin n,U (x (i.succAbove j)) := by linarith [ (hu (x i)).2 ]
      unfold h
      rw [← exp_sum,← mul_left_comm,← exp_add]
      nth_rw 1 [← mul_one (F (x i))]
      exact mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr ht) (hF (x i))
    · unfold h
      exact mul_nonneg (exp_pos _).le (mul_nonneg (hF _) (prod_nonneg (fun _ _ => (exp_pos _).le)))
  refine (Probe.mono _ hp).trans ?_
  rw [Probe.scale]
  have he : avg (iid μ (Fin (n+1))) h =
      (avg μ (fun t => exp (U t)))^n*avg μ F := by
    rw [iid_as_tensor,tensor_at _ i]
    unfold h
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    simp_rw [Probe.scale]
    rw [← iid_as_tensor,iid_prod_expect μ (fun _ : Fin n => fun x => exp (U x))]
    simp only [prod_const,card_univ,Fintype.card_fin,scale_right]
    ring
  rw [he]
  have hpow := pow_le_pow_left₀ (Probe.nonneg _ (fun x => (exp_pos (U x)).le))
    (exp_input_mean μ U hu) n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Probe.nonneg _ hF))
    (exp_pos (1-T)).le).trans_eq ?_
  rw [← exp_natCast_mul,← mul_assoc,← exp_add]
  ring_nf

theorem selected_prior_tail (μ : Probe.Law X) (U F : X → ℝ)
    (hu : ∀ x,U x∈Set.Icc (0:ℝ) 1) (hF : ∀ x,0≤F x) (T : ℝ) :
    avg (iid μ (Fin (n+1))) (fun x => if T≤∑ j,U (x j) then ∑ i,F (x i) else 0) ≤
      ((n:ℝ)+1)*exp (1-T+(n:ℝ)*(exp 1-1)*avg μ U)*avg μ F := by
  have h (x : Fin (n+1) → X) :
      (if T≤∑ j,U (x j) then ∑ i,F (x i) else 0) =
        ∑ i, if T≤∑ j,U (x j) then F (x i) else 0 := by
    split <;> simp_all
  simp_rw [h,avg_finite_sum]
  have q := sum_le_sum (s:=(univ : Finset (Fin (n+1)))) (fun i _ => one_selected_prior_tail μ U F hu hF i T)
  convert q using 1
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_succ]
  ring

end Response.ERLower

#print axioms Response.ERLower.selected_prior_tail
