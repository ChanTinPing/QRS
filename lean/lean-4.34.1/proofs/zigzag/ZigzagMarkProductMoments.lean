module

public import ZigzagMarkSubgaussian
@[expose] public section

/-! The first and second moments of sums of independent normalized
marks over an actual finite vertex set. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

omit [Fintype Ω] in
theorem markMean_fintype_irrel (F G : Fintype Ω) (μ f : Ω → ℝ) :
    @markMean Ω F μ f = @markMean Ω G μ f := by
  unfold markMean
  exact sum_congr (by ext a; simp only [mem_univ]) (fun _ _ => rfl)

theorem markProduct_restrict (μ f : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1) (S : Finset V) :
    markMean (markProductMass μ) (fun a => ∏ v ∈ S, f v (a v)) =
      ∏ v ∈ S, markMean (μ v) (f v) := by
  let w (v : V) (a : Ω) := if v ∈ S then f v a else 1
  have lhs (a : V → Ω) : (∏ v ∈ S, f v (a v)) = ∏ v, w v (a v) := by
    unfold w
    rw [← prod_filter]
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
  simp_rw [lhs]
  unfold markMean markProductMass
  simp_rw [← prod_mul_distrib]
  have e : (∏ v, ∑ a, μ v a*w v a) = ∑ a : V → Ω, ∏ v, μ v (a v)*w v (a v) := by
    simp only [prod_univ_sum]
    simp
  rw [← e]
  have row (v : V) : (∑ a, μ v a*w v a) = if v ∈ S then ∑ a, μ v a*f v a else 1 := by
    unfold w
    by_cases h : v ∈ S <;> simp [h,total v]
  simp_rw [row,← prod_filter]
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and]

theorem markProduct_single (μ : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1) (v : V) (f : Ω → ℝ) :
    markMean (markProductMass μ) (fun a => f (a v)) = markMean (μ v) f := by
  simpa only [prod_singleton] using markProduct_restrict μ (fun _ => f) total {v}

theorem markProduct_pair (μ f : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1) {v w : V} (neq : v ≠ w) :
    markMean (markProductMass μ) (fun a => f v (a v)*f w (a w)) = markMean (μ v) (f v)*markMean (μ w) (f w) := by
  have off : v ∉ ({w}:Finset V) := by simpa only [mem_singleton]
  simpa only [prod_insert off,prod_singleton] using markProduct_restrict μ f total {v,w}

theorem markProduct_sum_mean (μ f : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1) (S : Finset V) :
    markMean (markProductMass μ) (fun a => ∑ v ∈ S, f v (a v)) =
      ∑ v ∈ S, markMean (μ v) (f v) := by
  unfold markMean
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => markProduct_single μ total v (f v)

theorem markProduct_square_mean_centered (μ f : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1)
    (centered : ∀ v, markMean (μ v) (f v) = 0) (S : Finset V) :
    markMean (markProductMass μ) (fun a => (∑ v ∈ S, f v (a v))^2) =
      ∑ v ∈ S, markMean (μ v) (fun a => (f v a)^2) := by
  have eq (a : V → Ω) :
      (∑ v ∈ S, f v (a v))^2 = ∑ v ∈ S, ∑ w ∈ S, f v (a v)*f w (a w) := by
    rw [pow_two,sum_mul]
    simp only [mul_sum]
  unfold markMean
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm,← sum_erase_add _ _ hv]
  have off (w : V) (hw : w ∈ S.erase v) :
      (∑ a, markProductMass μ a*(f v (a v)*f w (a w))) = 0 := by
    change markMean (markProductMass μ) (fun a => f v (a v)*f w (a w)) = 0
    rw [markProduct_pair μ f total (mem_erase.mp hw).1.symm,centered,zero_mul]
  simp only [sum_congr rfl off,sum_const_zero,zero_add,← pow_two]
  exact markProduct_single μ total v (fun a => (f v a)^2)

theorem markProduct_affine_square_mean (μ f : V → Ω → ℝ) (total : ∀ v, ∑ a, μ v a = 1)
    (centered : ∀ v, markMean (μ v) (f v) = 0) (variance : ∀ v, markMean (μ v) (fun a => (f v a)^2) = 1)
    (S : Finset V) :
    markMean (markProductMass μ) (fun a => (1+∑ v ∈ S, f v (a v))^2) = 1+S.card := by
  have h₁ := markProduct_sum_mean μ f total S
  have h₂ := markProduct_square_mean_centered μ f total centered S
  have t := markProductMass_total μ total
  simp only [centered,sum_const_zero] at h₁
  simp only [variance,sum_const,nsmul_eq_mul,mul_one] at h₂
  unfold markMean at *
  have e (a : V → Ω) : markProductMass μ a*(1+∑ v ∈ S, f v (a v))^2 =
      markProductMass μ a+2*(markProductMass μ a*(∑ v ∈ S, f v (a v)))+
        markProductMass μ a*(∑ v ∈ S, f v (a v))^2 := by ring
  simp_rw [e,sum_add_distrib,← mul_sum,t]
  rw [h₁,h₂]
  ring

end Response.Zigzag.Replica.FibreRepair
