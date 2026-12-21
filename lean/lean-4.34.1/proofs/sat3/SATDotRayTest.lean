module

public import SATDotRayCharge
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open Observation
set_option maxHeartbeats 1600000

abbrev Profile := ℕ → ℕ → ℝ

def test (n : ℕ) (f g : Profile) := ∑ i ∈ range n, ∑ j ∈ range n,
  coeff i * f (i+2) j * g (i+2) j

theorem charge_nonneg (n : ℕ) (f : Profile) : 0 ≤ charge n f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by unfold coeff; positivity) (sq_nonneg _)

theorem tester (n : ℕ) (f g : Profile) (d : ℝ) (hd : 0 ≤ d) (hf : charge n f ≤ d^2) :
    test n f g ≤ d * Real.sqrt (charge n g) := by
  let u := fun (f : Profile) (i : ℕ × ℕ) => Real.sqrt (coeff i.1) * f (i.1+2) i.2
  have h (f : Profile) : (∑ i ∈ range n ×ˢ range n, (u f i)^2) = charge n f := by
    rw [sum_product]
    have hc (i : ℕ) : (Real.sqrt (coeff i))^2 = coeff i :=
      Real.sq_sqrt (by unfold coeff;positivity)
    simp only [u,mul_pow,hc,charge]
  have ht : (∑ i ∈ range n ×ˢ range n, u f i * u g i) = test n f g := by
    rw [sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [u]
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (by unfold coeff; positivity),←mul_assoc]
  rw [←ht]
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  rw [h,h]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hd,hf⟩) (Real.sqrt_nonneg _)

theorem via_test (n : ℕ) (f : Profile) (d : ℝ)
    (h : test n f f ≤ d * Real.sqrt (charge n f)) : charge n f ≤ d^2 := by
  have h₁ := Real.sq_sqrt (charge_nonneg n f)
  have he : test n f f = charge n f := by simp only [charge,test,sq,mul_assoc]
  rw [he] at h
  nlinarith only [h,h₁,sq_nonneg (d-Real.sqrt (charge n f))]

theorem charge_triangle (n : ℕ) (f g : Profile) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : charge n f ≤ d^2) (hg : charge n g ≤ e^2) :
    charge n (fun i j => f i j + g i j) ≤ (d+e)^2 := by
  let h := fun i j => f i j + g i j
  apply via_test
  have h₁ := add_le_add (tester n f h d hd hf) (tester n g h e he hg)
  rw [add_mul]
  have hu (u : Profile) : test n (fun i j => f i j + g i j) u = test n f u + test n g u := by
    simp only [test,mul_add,add_mul,sum_add_distrib]
  rw [hu]
  exact h₁

#print axioms charge_triangle
end Response.SAT.Reflection.Ray
