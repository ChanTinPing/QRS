module

public import Response.ER.Deletion
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable (V C : Type) [Fintype V] [DecidableEq V] [Nontrivial V]

def time (M j : ℕ) := ∑ m ∈ range M, H (draw V) (win C j) m ∅

theorem crude (M j : ℕ) : time V C M (j+1) - time V C M j ≤ M := by
  have h : 0 ≤ time V C M j := sum_nonneg fun m _ => H_nonneg _ _ (win_low C j) m _
  apply (sub_le_self _ h).trans
  have hh := sum_le_sum (s := range M) fun m _ =>
    H_le (draw V) _ (win_high C (j+1)) m ∅
  simpa [time] using hh

theorem sum_step {K : ℝ} {M j r : ℕ}
    (h : ∀ v : V, ∑ m ∈ range M,
      H (draw V) (lost C j * H (draw V) (live C v j) r) m ∅ ≤ K) :
    time V C M (j+1) - time V C M j ≤ r + (Fintype.card V:ℝ)/(j+1) * K := by
  let F := (win C (j+1) : Graph V → ℝ)
  let G := H (draw V) F r
  let Z := ∑ m ∈ range M, H (draw V) G m ∅
  have h1 : time V C M (j+1) - Z ≤ r := by
    have hu := unweighted (draw V) (win_low C (j+1)) (win_high C _) r M ∅
    simpa only [time,Z,H,F,G,map_sub,Pi.sub_apply,sum_sub_distrib] using hu
  have h2 : ((j:ℝ)+1)*(Z-time V C M j) ≤ (Fintype.card V:ℝ)*K := by
    have hh (m : ℕ) : ((j:ℝ)+1)*(H (draw V) G m ∅ - H (draw V) (win C j) m ∅) ≤
        ∑ v : V, H (draw V) (lost C j * H (draw V) (live C v j) r) m ∅ := by
      have hi := plain_mono (draw V) m (prescribed_sum C j r) ∅
      rw [map_smul,map_sub,map_sum,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_apply] at hi
      exact hi
    unfold Z time
    rw [← sum_sub_distrib,mul_sum]
    apply (sum_le_sum (fun m _ => hh m)).trans
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun v _ => h v)
  have h3 : Z - time V C M j ≤ (Fintype.card V:ℝ)/(j+1)*K := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h2
  linarith only [h1,h3]

theorem round {x : ℝ} (hx : 1 ≤ x) {K : ℝ} (hk : 0 ≤ K) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) + x * (K * (r:ℝ)^(-(3:ℝ)/80)) ≤
      (2+K) * x ^ ((80:ℝ)/83) := by
  have hx0 : 0 < x := by linarith
  let y := x ^ ((80:ℝ)/83)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  let r := ⌈y⌉₊
  have hr : y ≤ (r:ℝ) := Nat.le_ceil _
  refine ⟨r,Nat.ceil_pos.mpr (by linarith),?_⟩
  have h1 : (r:ℝ) ≤ 2*y := by
    have hh : (r:ℝ) < y+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have he : x * y^(-(3:ℝ)/80) = y := by
    rw [show x*y^(-(3:ℝ)/80) = x^((1:ℝ)) * y^(-(3:ℝ)/80) by rw [Real.rpow_one]]
    unfold y
    rw [← Real.rpow_mul hx0.le,← Real.rpow_add hx0]
    norm_num
  have h2 : x * (K*(r:ℝ)^(-(3:ℝ)/80)) ≤ K*y := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hk
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by linarith : 0 < y) hr (by norm_num)) hx0.le).trans_eq he
  rw [add_mul]
  exact add_le_add h1 h2
end Response.ER.Delay
