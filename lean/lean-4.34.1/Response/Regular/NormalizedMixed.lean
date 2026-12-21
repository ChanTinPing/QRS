module

public import Response.Regular.ProfileRatios
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p q k : ℝ}

theorem mixed_profile {a : Labels C} {r m : Labels C → ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (floor : 1-1/10^20 ≤ q^2) (cap : (q/(1-p)^2)^2 ≤ 1+1/10^20)
    (nr : ∀ b, 0 ≤ r b) (nm : ∀ b, 0 ≤ m b) (sharp : SharpMargins r k)
    (l : 1/16 ≤ ∑ b, m b) (u : (∑ b, m b) ≤ 1+1/10^18)
    (hard : ∀ b, hardPair b = true →
      (1-1/10^20)*(tensor q p a b*r b) ≤ m b ∧ m b ≤ (1+1/10^20)*(tensor q p a b*r b)) :
    MixedProfile a (normalized m) r k := by
  have d : 0 < ∑ b, m b := by linarith
  refine profile_of_ratios a hk nr (fun i => div_nonneg (nm i) d.le) sharp ?_
  intro i hi j hj
  have h : hardPair (i,j) = true := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hi).2
    obtain ⟨y,_,f⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hj).2
    rw [← e,← f]
    rfl
  have b := compatible_kernel_floor hp hl hq a.1 i (Finset.mem_erase.mp hi).1
  have c := compatible_kernel_floor hp hl hq a.2 j (Finset.mem_erase.mp hj).1
  have fl : 1-1/10^20 ≤ tensor q p a (i,j) := by
    rw [sq] at floor
    exact floor.trans (mul_le_mul b c hq (hq.trans b))
  have up := (tensor_range hp hl hq a (i,j)).2.1.trans cap
  have n := nr (i,j)
  obtain ⟨low,high⟩ := hard (i,j) h
  unfold normalized
  rw [le_div_iff₀ d,div_le_iff₀ d]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right fl n,low,
      mul_le_mul_of_nonneg_left u n,n]
  · linarith only [mul_le_mul_of_nonneg_right up n,high,
      mul_le_mul_of_nonneg_left l n,n]

end Response.Regular
