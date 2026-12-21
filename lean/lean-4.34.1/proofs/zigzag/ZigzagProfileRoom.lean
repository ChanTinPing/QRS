module

public import ZigzagProfileRealize
public import ZigzagPositiveBatch
@[expose] public section

/-! Both leading multiplicities are macroscopic. Consequently the same
rounded profile is available on every residue of one retained type. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {n b k x m s : ℕ} {y K : ℝ}

theorem second_lower (hb : 50 ≤ b) (hl : 2 ≤ gap b y) (hu : gap b y ≤ 12) :
    floorPrice / 32 ≤ p b y (b-2) := by
  have hp := (p_pos (by omega : 2 ≤ b) y (b-2)).le
  have he := Tilt.ratio b (b-2) y
  rw [show b-2+1=b-1 by omega,Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at he
  have ht := mul_le_mul_of_nonneg_left (bound_exp hb hl) hp
  rw [← he,show (2:ℝ)^b = 2^(b-2)*4 by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ b)]] at ht
  have hc := MenuAnchor.last_lower hb hu
  have hb' : 50 ≤ (b:ℝ) := by exact_mod_cast hb
  have he' : p b y (b-1)*(b/2:ℝ) ≤ p b y (b-2)*(16*b) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(b-2) by positivity)
    rw [mul_assoc (p b y (b-1))]
    exact le_trans (mul_le_mul_of_nonneg_left (show (b/2:ℝ)*2^(b-2) ≤
      ((b:ℝ)-2+1)*2^(b-2) from mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (p_pos (by omega : 2 ≤ b) y _).le)
      (ht.trans_eq (by ring))
  apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by positivity)
  linarith only [he',mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) b)]

def roomy (b k : ℕ) := 32*(b:ℝ)^2 ≤ k*floorPrice

theorem ready (hb : 50 ≤ b) (hl : 2 ≤ gap b y) (hu : gap b y ≤ 12)
    (hr : roomy b k) :
    (b:ℝ)^2 ≤ k*p b y (b-2) ∧ (b:ℝ)^2 ≤ k*p b y (b-1) := by
  unfold roomy at hr
  have hk : (0:ℝ) ≤ k := by positivity
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (second_lower hb hl hu) hk],
    by linarith [mul_le_mul_of_nonneg_left (MenuAnchor.last_lower hb hu) hk,sq_nonneg (b:ℝ)]⟩

theorem residual_gap (hk : Bracket n b K) (hf : 20*s*b ≤ 2*n) :
    let y := yStar b (X n b s) (J K s)
    2 ≤ gap b y ∧ gap b y ≤ 12 := by
  dsimp only
  rw [gap_eq (by have := hk.size;omega) (stationary hk hf)]
  refine ⟨?_,(hk.room hf).2.2.2.2⟩
  rw [le_sub_comm,div_le_iff₀ (hk.room hf).1]
  unfold X J
  linarith [hk.high,Nat.cast_nonneg (α:=ℝ) s]

theorem roomy_window {u B : ℕ → ℕ} {δ : ℝ} (h : Peak u B δ) :
    ∀ᶠ i in atTop, ∀ j : ℕ, (u i:ℝ) ≤ 8*(B i:ℝ)*j → roomy (B i) j := by
  have hz := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<256)).mul (h.small.nat 3)).smaller
    ((OrderAt.base h.large).mul (OrderAt.fixed h.large floor_pos)) h.large (by norm_num)
  filter_upwards [hz,h.small.pos] with i hi hp j hj
  unfold roomy
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<8*B i by positivity)
  linarith only [hi,mul_le_mul_of_nonneg_right hj floor_pos.le]

#print axioms second_lower
#print axioms roomy_window
end Response.Zigzag.Replica.Profile
