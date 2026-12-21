module

public import Response.SATSign.FiniteResponse
public import Response.SATSign.AffineExp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
@[expose] public section

namespace Response.SATSign
open Finset

/-- Signed polynomial bound for the orbit, Schur rows, and face certificates.
The same perturbation v must be used in every exponential. -/
theorem signed_affine_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c l eps rem E R : ι → ℝ) (p : ι → κ → ℝ) (v r : κ → ℝ)
    (hv : ∀ j, |v j| ≤ r j) (he : ∀ i, |eps i| ≤ E i)
    (hr : ∀ i, 0 ≤ rem i ∧ rem i ≤ R i) :
    let w := fun i => c i*l i;
    let budget := (∑ j, |∑ i, w i*p i j| * r j) + ∑ i, |c i| *E i;
    let total := ∑ i, c i*(l i*(1+∑ j,p i j*v j)+eps i+rem i);
    (∑ i,w i) - budget + (∑ i,min (c i) 0*R i) ≤ total ∧
    total ≤ (∑ i,w i) + budget + (∑ i,max (c i) 0*R i) := by
  dsimp
  have hShared := shared_radius (fun i => c i*l i) p v r hv
  have hEps : |∑ i,c i*eps i| ≤ ∑ i, |c i| *E i := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  have hRemLower : ∑ i,min (c i) 0*R i ≤ ∑ i,c i*rem i := by
    apply sum_le_sum
    intro i _
    by_cases hp : 0 ≤ c i
    · simpa [min_eq_right hp] using mul_nonneg hp (hr i).1
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hp))]
      exact mul_le_mul_of_nonpos_left (hr i).2 (le_of_lt (lt_of_not_ge hp))
  have hRemUpper : ∑ i,c i*rem i ≤ ∑ i,max (c i) 0*R i := by
    apply sum_le_sum
    intro i _
    by_cases hp : 0 ≤ c i
    · rw [max_eq_left hp]
      exact mul_le_mul_of_nonneg_left (hr i).2 hp
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hp)), zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hp)) (hr i).1
  have hx :
      (∑ i,c i*(l i*(1+∑ j,p i j*v j)+eps i+rem i)) =
      (∑ i,c i*l i) + (∑ i,(c i*l i)*∑ j,p i j*v j) +
        (∑ i,c i*eps i)+(∑ i,c i*rem i) := by
    simp [mul_add, sum_add_distrib, mul_assoc]
  rw [hx]
  obtain ⟨hS₁,hS₂⟩ := abs_le.mp hShared
  obtain ⟨hE₁,hE₂⟩ := abs_le.mp hEps
  exact ⟨by linarith,by linarith⟩

/-- Taylor remainder at any signed displacement in terms of its absolute
radius. The exact factor 1/2 is the factorial inequality on the full
series; it is not a floating-point estimate. -/
theorem expResid_le_sq {t z r : ℝ} (h : |z-t| ≤ r) :
    expResid t z ≤ Real.exp (t+r) * r^2/2 := by
  let x := z-t
  have h0 : 0 ≤ r := (abs_nonneg x).trans h
  let f := fun n : ℕ => x^n / (n.factorial : ℝ)
  let G := fun n : ℕ => r^n / (n.factorial : ℝ)
  have hf : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hG : HasSum G (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have hn : Summable (fun n => f (n+2)) := (summable_nat_add_iff 2).2 hf.summable
  have hx := hf.summable.sum_add_tsum_nat_add 2
  rw [hf.tsum_eq] at hx
  have hx0 : (∑ i ∈ range 2, f i) = 1+x := by
    simp [f,sum_range_succ,Nat.factorial]
  rw [hx0] at hx
  have hterm (n : ℕ) : f (n+2) ≤ (r^2/2) * G n := by
    change x^(n+2)/((n+2).factorial : ℝ) ≤ (r^2/2)*(r^n/(n.factorial : ℝ))
    have hpow : x^(n+2) ≤ r^(n+2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg x) h _
    have hfact : 2*(n.factorial:ℝ) ≤ ((n+2).factorial : ℝ) := by
      push_cast [Nat.factorial_succ]
      nlinarith [show (0:ℝ) ≤ (n.factorial:ℝ) by positivity,
        show (0:ℝ) ≤ (n:ℝ) * (n.factorial:ℝ) by positivity,
        show (0:ℝ) ≤ (n:ℝ)^2 * (n.factorial:ℝ) by positivity]
    have hg : 0 < 2 * (n.factorial:ℝ) := by positivity
    calc
      _ ≤ r^(n+2)/((n+2).factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ r^(n+2)/(2*(n.factorial : ℝ)) := div_le_div_of_nonneg_left (pow_nonneg h0 _) hg hfact
      _ = _ := by rw [pow_add]; ring
  have hs := hn.tsum_le_tsum hterm (hG.mul_left (r^2/2)).summable
  rw [(hG.mul_left (r^2/2)).tsum_eq] at hs
  have hr : Real.exp x-1-x ≤ (r^2/2)*Real.exp r := by linarith
  have h1 := mul_le_mul_of_nonneg_left hr (Real.exp_pos t).le
  have hz : Real.exp z = Real.exp t * Real.exp x := by
    rw [← Real.exp_add,show t+x=z by unfold x; ring]
  have htr : Real.exp (t+r) = Real.exp t * Real.exp r := Real.exp_add _ _
  unfold expResid
  rw [hz,htr]
  unfold x at h1
  linarith

end Response.SATSign
