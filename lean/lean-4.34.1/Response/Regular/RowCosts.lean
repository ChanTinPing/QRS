module

public import Response.Regular.BasicWeights
public import Response.Regular.CentreMargins
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C]

def reciprocalRoot (k : ℝ) := 1 / √k

theorem root_scale {k : ℝ} (hk : 1 ≤ k) :
    0 < reciprocalRoot k ∧ reciprocalRoot k ≤ 1 ∧ reciprocalRoot k ^ 2 * k = 1 := by
  have p : 0 < k := by linarith
  unfold reciprocalRoot
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    simpa using sqrt_le_sqrt hk
  · rw [div_pow,sq_sqrt p.le,div_mul_cancel₀ _ p.ne',one_pow]

structure RowCosts (k D : ℝ) (r μ e V W : Labels C → ℝ) : Prop where
  energy : (∑ a, (μ a+r a)*(e a)^2) ≤ 18*D
  base : (∑ a, (μ a+r a)*(V a)^2) ≤ 1000000000*D
  soft : (∑ a, r a*softRow a*(V a)^2) ≤ 1000000000*D/k
  masked : (∑ a, (μ a+r a)*(W a)^2) ≤ 2400000000000*k*D

theorem row_costs {k D S : ℝ} (r μ e : Labels C → ℝ)
    (hk : 1 ≤ k) (s : 0 ≤ S) (h : S ≤ 60000000*D) (d : 0 ≤ D)
    (rn : ∀ a, 0 ≤ r a) (mn : ∀ a, 0 ≤ μ a)
    (n : ∑ a, r a = 1) (m : ∑ a, μ a = 1)
    (low : ∀ a, 1/(32*k^2) ≤ μ a)
    (rows : ∀ i, (∑ j, r (i,j)) ≤ 4/k) (cols : ∀ j, (∑ i, r (i,j)) ≤ 4/k)
    (mr : ∀ i, (∑ j, μ (i,j)) ≤ 4/k) (mc : ∀ j, (∑ i, μ (i,j)) ≤ 4/k)
    (g : ∀ a, 0 ≤ e a ∧ e a ≤ 3)
    (e1 : (∑ a, r a*e a) ≤ 2*D/k)
    (e2 : (∑ a, (μ a+r a)*e a) ≤ 6*D) :
    let V := basicSize S e
    RowCosts k D r μ e V (maskSize (reciprocalRoot k) V) := by
  intro V
  let w := fun a => μ a+r a
  have p : 0 < k := by linarith
  have nn (a) : 0 ≤ w a := add_nonneg (mn a) (rn a)
  have v (a) : 0 ≤ V a := sqrt_nonneg _
  have n2 : ∑ a, w a ≤ 2 := by unfold w; rw [Finset.sum_add_distrib,m,n]; norm_num
  obtain ⟨b,c⟩ := basic_weights w r e p s h d rn (fun a => (g a).1)
    n2 (soft_weight rn (rows none) (cols none)) e1 e2
  obtain ⟨z,_,u⟩ := root_scale hk
  have r' (i) : (∑ j, w (i,j)) ≤ 8/k := by
    unfold w
    rw [Finset.sum_add_distrib]
    exact (add_le_add (mr i) (rows i)).trans_eq (by ring)
  have c' (j) : (∑ i, w (i,j)) ≤ 8/k := by
    unfold w
    rw [Finset.sum_add_distrib]
    exact (add_le_add (mc j) (cols j)).trans_eq (by ring)
  refine ⟨?_,b,c,?_⟩
  · have x (a) : w a * e a^2 ≤ 3*(w a*e a) := by
      have t : e a^2 ≤ 3*e a := by nlinarith [(g a).1,(g a).2]
      linarith only [mul_le_mul_of_nonneg_left t (nn a)]
    have y := Finset.sum_le_sum (s:=Finset.univ) fun a _ => x a
    rw [← Finset.mul_sum] at y
    refine y.trans ?_
    exact (mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)
  · have a := masked_weight hk u.le w V v z.le nn
      (fun i => (low i).trans (le_add_of_nonneg_right (rn i))) n2 r' c'
    exact a.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2400*k)).trans_eq (by ring))

end Response.Regular
