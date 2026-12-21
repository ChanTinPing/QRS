module

public import SATDotMomentAxis
public import Mathlib.Analysis.Convex.Mul
@[expose] public section

/-! Turn the rounded endpoint data into lower affine factors on one
checked cell. No search, table of sampled probabilities or derivative
oracle is used. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real Finset

theorem pow_lower_tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (n : ℕ) :
    m^n+(n:ℝ)*m^(n-1)*(x-m) ≤ x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hie := mul_le_mul_of_nonneg_left ih hx
      have hpos : 0 ≤ ((n:ℝ)+1)*m^n*(x-m)^2 :=
        mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hm n)) (sq_nonneg _)
      simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ] at hie ⊢
      have he : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
      rw [he]
      nlinarith only [hie,hpos]

theorem pow_upper_chord {x l r a b : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hx : x = a*l+b*r) (n : ℕ) :
    x^n ≤ a*l^n+b*r^n := by
  rw [hx]
  exact (convexOn_pow n).2 hl hr ha hb hs

theorem convex_weights {x l r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (h : l < r) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ x=a*l+b*r := by
  have hn : r-l ≠ 0 := (sub_pos.mpr h).ne'
  refine ⟨(r-x)/(r-l),(x-l)/(r-l),div_nonneg (sub_nonneg.mpr hr) (sub_pos.mpr h).le,
    div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr h).le,?_,?_⟩
  · field_simp [hn]
    ring
  · field_simp [hn]
    ring

theorem affine_end_lower {a b x l r e₀ e₁ A B m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) (hx : x=a*l+b*r)
    (h₀ : e₀ ≤ A+(l-m)*B) (h₁ : e₁ ≤ A+(r-m)*B) :
    a*e₀+b*e₁ ≤ A+(x-m)*B := by
  rw [hx]
  have he : a*(A+(l-m)*B)+b*(A+(r-m)*B)=A+(a*l+b*r-m)*B := by
    linear_combination (A-m*B)*h
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ ha)
    (mul_le_mul_of_nonneg_left h₁ hb)).trans_eq he

theorem p_endpoint_to_tangent {q p m lo hi : ℝ} (hq : 0 ≤ q)
    (hm : 0 < 1-q*m) (hl : 0 < lo) (hh : 0 < hi)
    (h1 : hi ≤ 1) (hbr : lo^2 ≤ 1-q*m ∧ 1-q*m ≤ hi^2) :
    (1-hi)^2/2+(p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤
      (1-√(1-q*m))^2/2+(p-m)*(q/2)*(1/√(1-q*m)-1) := by
  let t := √(1-q*m)
  have ht : 0 < t := sqrt_pos.mpr hm
  obtain ⟨h₀,h₂⟩ := positive_sqrt_bracket hm.le hl.le hh.le hbr
  change (1-hi)^2/2+(p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤ _
  have hB : (1-hi)^2 ≤ (1-t)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left h₂ _) 2
  have hx : (p-m)*(q/2)*(1/(if p < m then lo else hi)-1) ≤
      (p-m)*(q/2)*(1/t-1) := by
    split_ifs with h
    · have hInv := sub_le_sub_right (one_div_le_one_div_of_le hl h₀) 1
      exact mul_le_mul_of_nonpos_left hInv
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity))
    · have hInv := sub_le_sub_right (one_div_le_one_div_of_le ht h₂) 1
      exact mul_le_mul_of_nonneg_left hInv
        (mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by positivity))
  change _ ≤ (1-t)^2/2+(p-m)*(q/2)*(1/t-1)
  linarith only [hB,hx]

theorem x_endpoint_to_tangent {y x m lo hi : ℝ} (hy : 0 ≤ y)
    (hm : 0 < 1-y*m) (hl : 0 < lo) (hh : 0 < hi)
    (hbr : lo^2 ≤ 1-y*m ∧ 1-y*m ≤ hi^2) :
    1/hi+(x-m)*(y/(2*(if x < m then lo else hi)^3)) ≤ 1/√(1-y*m)+(x-m)*(y/(2*(√(1-y*m))^3)) := by
  let t := √(1-y*m)
  have ht : 0 < t := sqrt_pos.mpr hm
  obtain ⟨h₀,h₂⟩ := positive_sqrt_bracket hm.le hl.le hh.le hbr
  have hB := one_div_le_one_div_of_le ht h₂
  have hd : (x-m)*(y/(2*(if x < m then lo else hi)^3)) ≤
      (x-m)*(y/(2*t^3)) := by
    split_ifs with h
    · exact mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_left hy (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h₀ 3) (by norm_num)))
        (by linarith only [h])
    · exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hy (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h₂ 3) (by norm_num)))
        (sub_nonneg.mpr (le_of_not_gt h))
  change _ ≤ 1/t+(x-m)*(y/(2*t^3))
  linarith only [hB,hd]


#print axioms pow_lower_tangent
#print axioms pow_upper_chord
#print axioms affine_end_lower
#print axioms p_endpoint_to_tangent
#print axioms x_endpoint_to_tangent
end Response.SATSign.DotMoment
