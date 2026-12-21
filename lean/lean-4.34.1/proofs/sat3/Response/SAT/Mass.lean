module

public import Response.SAT.Wing
@[expose] public section
open Finset Complex
noncomputable section
namespace Response.SAT.Disk
variable {ι : Type} [Fintype ι]
variable {c u v : ι → ℝ} {a b k : ℝ} {p : ℂ}

theorem std_one {u v x y : ℝ}
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    1 ≤ std u v x y := by
  have he {r t : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
      join r t ≤ 1 := by unfold join; nlinarith [hr.2,ht.2]
  rw [std_eq,one_le_div (mul_pos (pow_pos (join_pos hu hx) _) (join_pos hv hy))]
  exact (mul_le_of_le_one_right (pow_pos (join_pos hu hx) _).le (he hv hy)).trans
    (pow_le_one₀ (join_pos hu hx).le (he hu hx))

theorem back_bound (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v) (k : ℝ) :
    pair c c (fun i j => backTest k (u i) (v i) (u j) (v j)) ≤ stdNorm c u v := by
  by_cases h : k ≤ 2
  · simp only [backTest,ite_eq_left h]
    exact pair_mono hc hc fun i j => std_one (hu i) (hv i) (hu j) (hv j)
  simp only [backTest,ite_eq_right h]
  exact backward_le hc hu hv (by linarith)

theorem swap_forward (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    pair c c (fun i j => forward a b (u j) (v j) (u i) (v i)) ≤ stdNorm c u v := by
  apply le_of_eq_of_le _ (forward_le hc hu hv ha hb)
  unfold pair
  rw [sum_comm]
  simp only [mul_comm]

def quadratic (c : ι → ℝ) (K : ι → ι → ℂ) :=
  ∑ i, ∑ j, ((c i*c j : ℝ) : ℂ) * K i j

theorem norm_quadratic (hc : ∀ i, 0 ≤ c i) {K : ι → ι → ℂ} {U V : ι → ι → ℝ}
    {r t : ℝ} (h : ∀ i j, ‖K i j‖ ≤ r*U i j+t*V i j) :
    ‖quadratic c K‖ ≤ r*pair c c U+t*pair c c V := by
  unfold quadratic pair
  simp only [mul_sum,← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hc i) (hc j))]
  apply (mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hc i) (hc j))).trans
  apply le_of_eq; ring
def response (c u v : ι → ℝ) (a b : ℂ) :=
  quadratic c (fun i j => kernel a b (u i) (v i) (u j) (v j))

theorem left_disk (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ < 1) :
    ‖response c u v ((a:ℂ)*(1-p)) b‖ ≤ 8*stdNorm c u v := by
  let k := (a:ℂ)*(1-p)*((b:ℂ)⁻¹-1)
  have hk : 0 ≤ k.re := by
    have hh : k = ↑(a*(b⁻¹-1))*(1-p) := by unfold k; push_cast; ring
    rw [hh,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re,one_re]
    exact mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr (one_le_inv₀ hb.1 |>.mpr hb.2)))
      (sub_nonneg.mpr ((re_le_norm p).trans hp.le))
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have he (i j : ι) :
      ‖kernel ((a:ℂ)*(1-p)) b (u i) (v i) (u j) (v j)‖ ≤
      4*forward (change a p) b (u i) (v i) (u j) (v j) +
      4*backward ‖k‖ (u i) (v i) (u j) (v j) := by
    rw [kernel,wing_eq _ _ hb']
    exact (norm_add_le _ _).trans (add_le_add (pos_left ha hb (hu i) (hv i) (hu j) (hv j) hp)
      (neg_left hk (times_mem (hu i) (hu j)).1.le (times_mem (hv i) (hv j)).1.le))
  apply (norm_quadratic hc (K := fun i j => kernel ((a:ℂ)*(1-p)) b (u i) (v i) (u j) (v j))
    (U := fun i j => forward (change a p) b (u i) (v i) (u j) (v j))
    (V := fun i j => backward ‖k‖ (u i) (v i) (u j) (v j)) (r := 4) (t := 4) he).trans
  linarith only [forward_le hc hu hv (change_mem ha hp) hb,backward_le hc hu hv (norm_nonneg k)]

theorem pos_swap (a b : ℂ) (u v x y : ℝ) :
    posTest a b u v x y = posTest b a x y u v := by
  rw [posTest,posTest,dc_swap a b u x,dc_swap a b v y,mul_comm a b]

theorem right_disk (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ < 1) :
    ‖response c u v a ((b:ℂ)*(1-p))‖ ≤ (4+64/9)*stdNorm c u v := by
  let k := (a:ℂ)*(((b:ℂ)*(1-p))⁻¹-1)
  have hk : -(1:ℝ)/2 ≤ k.re := negative_ratio ha.1.le ha.2 hb.1 hb.2 hp
  have hb' : (b:ℂ)*(1-p) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hb.1.ne') (norm_pos_iff.mp (retention hp).1)
  have he (i j : ι) :
      ‖kernel a ((b:ℂ)*(1-p)) (u i) (v i) (u j) (v j)‖ ≤
      4*forward (change b p) a (u j) (v j) (u i) (v i) +
      64/9*backTest ‖k‖ (u i) (v i) (u j) (v j) := by
    rw [kernel,wing_eq _ _ hb',pos_swap]
    exact (norm_add_le _ _).trans (add_le_add (pos_left hb ha (hu j) (hv j) (hu i) (hv i) hp)
      (neg_bound hk (Set.Ioc_subset_Icc_self (times_mem (hu i) (hu j)))
        (Set.Ioc_subset_Icc_self (times_mem (hv i) (hv j)))))
  apply (norm_quadratic hc (K := fun i j => kernel a ((b:ℂ)*(1-p)) (u i) (v i) (u j) (v j))
    (U := fun i j => forward (change b p) a (u j) (v j) (u i) (v i))
    (V := fun i j => backTest ‖k‖ (u i) (v i) (u j) (v j)) (r := 4) (t := 64/9) he).trans
  linarith only [swap_forward hc hu hv (change_mem hb hp) ha,back_bound hc hu hv ‖k‖]
end Response.SAT.Disk
#print axioms Response.SAT.Disk.right_disk

