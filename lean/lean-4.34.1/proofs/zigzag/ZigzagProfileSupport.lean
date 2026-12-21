module

public import ZigzagProfileBatch
@[expose] public section

/-! A uniform Gaussian tail bound for the tilted histogram, derived by
iterating the adjacent ratio. In particular rounding removes every block
farther than O(√b) below the cap. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt
variable {b i j g k x : ℕ} {y : ℝ} {f : ℕ → ℕ}

theorem strong_price (hb : 50 ≤ b) (hg : gap b y ≤ 12) :
    (b:ℝ) * 2^(b-1) ≤ 2^31 * exp y := by
  obtain ⟨j,hj,hp⟩ := Tilt.high hb hg
  have h := promote hb hj hp (b-1) (by omega)
  have he := Tilt.ratio b (b-1) y
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,sub_add_cancel] at he
  have hh := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (b:ℝ)*2^(b-1))).trans_eq he
  have hu : beta * ((b:ℝ)*2^(b-1)) ≤ exp y := by
    apply le_of_mul_le_mul_left _ (p_pos (by omega : 2 ≤ b) y (b-1))
    linarith only [hh]
  unfold beta at hu
  linarith only [hu,exp_pos y]

theorem jump (hb : 50 ≤ b) (hg : gap b y ≤ 12) (hi : i+g = b-1) :
    p b y i * 2^g ≤ 2^31 * p b y (i+1) := by
  have h : 2 ≤ b := by omega
  have hh := mul_le_mul_of_nonneg_left (strong_price hb hg) (p_pos h y i).le
  rw [← hi,pow_add] at hh
  have he := Tilt.ratio b i y
  have he' : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ)*2^i by positivity)
  have hw := mul_le_mul_of_nonneg_left he'
    (show 0 ≤ (2:ℝ)^31*p b y (i+1)*2^i by have := p_pos h y (i+1);positivity)
  linarith only [hw,he,hh]

theorem gaussian (hb : 50 ≤ b) (hg : gap b y ≤ 12) (hi : i+g = b-1) :
    p b y i * 2^(g.choose 2) ≤ 2^(31*g) := by
  induction g generalizing i with
  | zero =>
    rw [show i = b-1 by omega]
    simpa using topProb_le (by omega : 2 ≤ b) y
  | succ g ih =>
    have he := jump hb hg (i:=i) (g:=g+1) hi
    have ht := mul_le_mul_of_nonneg_left (ih (i:=i+1) (by omega)) (show (0:ℝ) ≤ 2^31 by positivity)
    rw [Nat.choose_succ_succ' g 1,Nat.choose_one_right,show 1+1=(2:ℕ) by rfl,pow_add,
      show 31*(g+1) = 31+31*g by ring,pow_add]
    have hh : p b y i * 2^g ≤ 2^31 * p b y (i+1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_succ g)) (p_pos (by omega : 2 ≤ b) y i).le).trans he
    linarith only [ht,mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^(g.choose 2) by positivity)]

theorem support (hb : 50 ≤ b) (hg : gap b y ≤ 12) (hf : Shape b x k y f)
    (hk : (k:ℝ) ≤ 2^b) (hi : i ∈ Ico 1 b) (hp : 0 < f i) :
    b-1 ≤ i + (64 + 2*Nat.sqrt b) := by
  by_cases h : i < b-2
  · let g := b-1-i
    have he := gaussian hb hg (i:=i) (g:=g) (by unfold g;omega)
    have hm := (hf.small i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,h⟩)).1
    have hh : (1:ℝ) ≤ k*p b y i := le_trans (by exact_mod_cast hp) hm
    have hl : (2:ℝ)^(g.choose 2) ≤ 2^(b+31*g) := by
      rw [pow_add]
      exact (le_mul_of_one_le_left (by positivity) hh).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul hk he
          (mul_nonneg (p_pos (by omega : 2 ≤ b) y i).le (by positivity)) (by positivity)))
    have hx := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hl
    rw [Nat.choose_two_right] at hx
    have hsq := Nat.lt_succ_sqrt b
    by_contra! hn
    have hu : 64+2*Nat.sqrt b < g := by unfold g;omega
    have hp' : g*(g-1) ≤ 2*(b+31*g)+1 := by omega
    have he' : g-1+1=g := by omega
    nlinarith [congrArg (g * ·) he',Nat.mul_le_mul hu.le hu.le,
      Nat.mul_le_mul hu.le (show 2*Nat.sqrt b+1 ≤ g-63 by omega)]
  omega

#print axioms support
end Response.Zigzag.Replica.Profile
