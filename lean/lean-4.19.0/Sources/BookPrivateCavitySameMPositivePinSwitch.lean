module

public import BookPrivateCavitySameMColorCrossBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {X Y : Type*}

theorem weighted_switching (bad : Finset X) (all : Finset Y) (R : X→Y→Bool)
    (a : X→ℝ) (b : Y→ℝ) (cOut cIn K : ℝ)
    (ha : ∀ x∈bad,0≤a x) (hb : ∀ y∈all,0≤b y)
    (hOut : ∀ x∈bad,cOut≤((all.filter (R x · = true)).card : ℝ))
    (hIn : ∀ y∈all,((bad.filter (R · y = true)).card : ℝ)≤cIn)
    (hRatio : ∀ x∈bad,∀ y∈all,R x y=true → a x≤K*b y)
    (hK : 0≤K) :
    cOut*(∑ x∈bad,a x)≤K*cIn*(∑ y∈all,b y) := by
  calc
    _ ≤ ∑ x∈bad,∑ y∈all, if R x y then a x else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hOut x hx) (ha x hx)
    _ ≤ ∑ x∈bad,∑ y∈all, if R x y then K*b y else 0 := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      split
      · exact hRatio x hx y hy ‹_›
      · exact le_refl _
    _ = ∑ y∈all,∑ x∈bad, if R x y then K*b y else 0 := Finset.sum_comm
    _ ≤ _ := by
      repeat rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (hIn y hy) (mul_nonneg hK (hb y hy))
      nlinarith only [h]

theorem positive_pin_weighted_switching (bad : Finset X) (all : Finset Y)
    (R : X→Y→Bool) (a : X→ℝ) (b : Y→ℝ)
    (d z c0 cOut cIn K : ℝ) (j added : ℕ)
    (hD : 0<d) (hz : 0<z) (h0 : 0<c0) (h0z : c0≤d*z)
    (hOut0 : 0<cOut) (hK : 0≤K) (hadded : added≤j)
    (ha : ∀ x∈bad,0≤a x) (hb : ∀ y∈all,0≤b y)
    (hOut : ∀ x∈bad,cOut*d^(2*added)≤((all.filter (R x · = true)).card : ℝ))
    (hIn : ∀ y∈all,((bad.filter (R · y = true)).card : ℝ)≤cIn*d^added)
    (hRatio : ∀ x∈bad,∀ y∈all,R x y=true → a x≤K*z^(j-added)*b y) :
    (∑ x∈bad,a x)≤(K*cIn/(cOut*c0^added))*z^j*(∑ y∈all,b y) := by
  have hw := weighted_switching bad all R a b _ _ _ ha hb hOut hIn hRatio
    (mul_nonneg hK (pow_nonneg hz.le _))
  have hwp := mul_le_mul_of_nonneg_right hw (pow_nonneg hz.le added)
  have hf : 0<d^added := pow_pos hD _
  have h' : cOut*(d*z)^added*(∑ x∈bad,a x)≤K*cIn*z^j*(∑ y∈all,b y) := by
    apply (mul_le_mul_iff_right₀ hf).mp
    rw [mul_pow,pow_mul] at *
    rw [show j=(j-added)+added by omega,pow_add]
    convert hwp using 1 <;> ring
  have hl : cOut*c0^added*(∑ x∈bad,a x)≤cOut*(d*z)^added*(∑ x∈bad,a x) := by
    have he := pow_le_pow_left₀ h0.le h0z added
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hOut0.le)
      (Finset.sum_nonneg ha)
  have hh := hl.trans h'
  have hC : 0<cOut*c0^added := mul_pos hOut0 (pow_pos h0 _)
  calc
    _ ≤ (K*cIn*z^j*(∑ y∈all,b y))/(cOut*c0^added) := by
      apply (le_div_iff₀ hC).mpr
      linarith only [hh]
    _ = _ := by ring

theorem positive_pin_weighted_switching_uniform_two
    (bad : Finset X) (all : Finset Y) (R : X→Y→Bool) (a : X→ℝ) (b : Y→ℝ)
    (d z c0 cOut cIn K : ℝ) (j added : ℕ)
    (hD : 0<d) (hz : 0<z) (h0 : 0<c0) (h0one : c0≤1) (h0z : c0≤d*z)
    (hOut0 : 0<cOut) (hIn0 : 0≤cIn) (hK : 0≤K) (hadded : added≤j) (hadded₂ : added≤2)
    (ha : ∀ x∈bad,0≤a x) (hb : ∀ y∈all,0≤b y)
    (hOut : ∀ x∈bad,cOut*d^(2*added)≤((all.filter (R x · = true)).card : ℝ))
    (hIn : ∀ y∈all,((bad.filter (R · y = true)).card : ℝ)≤cIn*d^added)
    (hRatio : ∀ x∈bad,∀ y∈all,R x y=true → a x≤K*z^(j-added)*b y) :
    (∑ x∈bad,a x)≤(K*cIn/(cOut*c0^2))*z^j*(∑ y∈all,b y) := by
  apply (positive_pin_weighted_switching bad all R a b d z c0 cOut cIn K j added
    hD hz h0 h0z hOut0 hK hadded ha hb hOut hIn hRatio).trans
  have hp : c0^2≤c0^added := by
    have hh : added=0 ∨ added=1 ∨ added=2 := by omega
    rcases hh with rfl|rfl|rfl
    · simpa using (pow_le_one₀ (n:=2) h0.le h0one)
    · simpa using (show c0^2≤c0 from by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h0one)])
    · exact le_rfl
  have hCross := div_le_div_of_nonneg_left (mul_nonneg hK hIn0)
    (mul_pos hOut0 (sq_pos_of_pos h0)) (mul_le_mul_of_nonneg_left hp hOut0.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCross (pow_nonneg hz.le j))
    (Finset.sum_nonneg hb)

end JSP960.BookPrivateCavity.SameM
