module

public import BookPrivateCavitySameMReservoirPins
public import Mathlib.Analysis.Complex.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {K : Type*} [DecidableEq K]

theorem small_product_exp_bound (b : ℝ) (hb : 0≤b) (n : ℕ) (hn : (n:ℝ)*b≤1/2) :
    (1+b)^n-1≤2*(n:ℝ)*b := by
  have hprod (m : ℕ) : (1+b)^m*(1-(m:ℝ)*b)≤1 := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ,Nat.cast_succ,mul_assoc]
        have hx : (1+b)*(1-((m:ℝ)+1)*b)≤1-(m:ℝ)*b := by
          nlinarith [mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (sq_nonneg b)]
        exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans ih
  have hh : 0<1-(n:ℝ)*b := by linarith
  have h1 := (le_div_iff₀ hh).mpr (hprod n)
  have h2 : 1/(1-(n:ℝ)*b)≤1+2*(n:ℝ)*b := by
    apply (div_le_iff₀ hh).mpr
    have ht : 0≤(n:ℝ)*b := by positivity
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hn)]
  linarith only [h1.trans h2]

theorem small_product_norm_bound (S : Finset K) (u : K→ℂ) (b : ℝ)
    (hb : 0≤b) (h : ∀ x∈S, ‖u x‖≤b) :
    ‖(∏ x∈S,(1-u x))-1‖≤(1+b)^S.card-1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
      rw [Finset.prod_insert hx,Finset.card_insert_of_not_mem hx,pow_succ]
      let P : ℂ := ∏ y∈S,(1-u y)
      change ‖(1-u x)*P-1‖≤(1+b)^S.card*(1+b)-1
      have hP : ‖P-1‖≤(1+b)^S.card-1 := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      have hu := h x (Finset.mem_insert_self _ _)
      have hu' : ‖1-u x‖≤1+b := by
        exact (norm_sub_le _ _).trans (by simpa [norm_one] using add_le_add_left hu 1)
      have he : (1-u x)*P-1=(1-u x)*(P-1)-u x := by ring
      rw [he]
      calc
        _ ≤ ‖(1-u x)*(P-1)‖+‖u x‖ := norm_sub_le _ _
        _ ≤ (1+b)*((1+b)^S.card-1)+b := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hu' hP (norm_nonneg _) (by positivity)) hu
        _ = _ := by ring

theorem small_product_near (S : Finset K) (u : K→ℂ) (b : ℝ)
    (hb : 0≤b) (h : ∀ x∈S, ‖u x‖≤b) (hsize : (S.card:ℝ)*b≤1/2) :
    ‖(∏ x∈S,(1-u x))-1‖≤2*(S.card:ℝ)*b :=
  (small_product_norm_bound S u b hb h).trans (small_product_exp_bound b hb _ hsize)

end JSP960.BookPrivateCavity.SameM.Reservoir
