module

public import SATNullBernsteinRect
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! Convert a signed monomial table to exact integer tensor Bernstein
controls. -/

noncomputable section
namespace Response.SATSign
open Finset

private theorem casteljau_const (n : ℕ) (c t : ℝ) : casteljau n (fun _=>c) t=c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [casteljau,show casteljauStep (fun _=>c) t=(fun _=>c) by funext i; unfold casteljauStep; ring]
    exact ih

theorem casteljau_scale (n : ℕ) (f : ℕ→ℝ) (a t : ℝ) :
    casteljau n (fun i=>a*f i) t=a*casteljau n f t := by
  simpa only [zero_mul,add_zero] using casteljau_mix n f f a 0 t

theorem casteljau_sum (n : ℕ) {I : Type*} (s : Finset I) (f : I→ℕ→ℝ) (t : ℝ) :
    casteljau n (fun i=>∑ j∈s, f j i) t=∑ j∈s, casteljau n (f j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,casteljau_const]
  | @insert j s hm ih =>
    simp only [sum_insert hm]
    have h := casteljau_mix n (f j) (fun i=>∑ k∈s, f k i) 1 1 t
    simpa only [one_mul,ih] using h

theorem casteljau_choose (n k : ℕ) (t : ℝ) :
    casteljau n (fun i => (i.choose k:ℝ)) t=(n.choose k:ℝ)*t^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [casteljau]
  | succ n ih =>
    cases k with
    | zero => simp only [Nat.choose_zero_right,Nat.cast_one,casteljau_const,pow_zero,mul_one]
    | succ k =>
      have hE : casteljauStep (fun i => (i.choose (k+1):ℝ)) t =
          fun i => (i.choose (k+1):ℝ)+t*(i.choose k:ℝ) := by
        funext i
        unfold casteljauStep
        change (1-t)*(i.choose (k+1):ℝ)+t*((i+1).choose (k+1):ℝ)=_
        rw [Nat.choose_succ_succ]
        push_cast
        ring
      rw [casteljau,hE]
      have h := casteljau_mix n (fun i=>(i.choose (k+1):ℝ)) (fun i=>(i.choose k:ℝ)) 1 t t
      simp only [one_mul] at h
      rw [h,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

def nullBernsteinScale (n : ℕ) : ℕ := (range (n+1)).lcm (fun k=>n.choose k)

private theorem nullBernsteinScale_pos (n : ℕ) : 0<nullBernsteinScale n := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun k hk => (Nat.choose_pos (by have := mem_range.mp hk; omega)).ne'

private theorem scale_div_mul {n k : ℕ} (hk : k∈range (n+1)) :
    ((nullBernsteinScale n/n.choose k:ℕ):ℝ)*(n.choose k:ℝ)=nullBernsteinScale n := by
  exact_mod_cast Nat.div_mul_cancel (Finset.dvd_lcm (f:=fun k=>n.choose k) hk)

def nullBernsteinControl (n : ℕ) (f : ℕ→ℤ) (i : ℕ) : ℤ :=
  ∑ k∈range (n+1), f k*((nullBernsteinScale n/n.choose k:ℕ):ℤ)*(i.choose k:ℤ)

theorem casteljau_control (n : ℕ) (f : ℕ→ℤ) (t : ℝ) :
    casteljau n (fun i => (nullBernsteinControl n f i:ℝ)) t =
      (nullBernsteinScale n:ℝ)*(∑ k∈range (n+1), (f k:ℝ)*t^k) := by
  simp only [nullBernsteinControl,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [casteljau_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [casteljau_scale,casteljau_choose]
  calc
    _ = (f k:ℝ)*(((nullBernsteinScale n/n.choose k:ℕ):ℝ)*(n.choose k:ℝ))*t^k := by ring
    _ = _ := by rw [scale_div_mul hk]; ring

def nullBernsteinControlRect (n m : ℕ) (f : ℕ→ℕ→ℤ) (i j : ℕ) : ℤ :=
  nullBernsteinControl n (fun k=>nullBernsteinControl m (f k) j) i

def nullMonomialRect (n m : ℕ) (f : ℕ→ℕ→ℤ) (x y : ℝ) : ℝ :=
  ∑ k∈range (n+1), ∑ l∈range (m+1), (f k l:ℝ)*x^k*y^l

theorem casteljauRect_control (n m : ℕ) (f : ℕ→ℕ→ℤ) (x y : ℝ) :
    casteljauRect n m (fun i j=>(nullBernsteinControlRect n m f i j:ℝ)) x y =
      ((nullBernsteinScale n:ℝ)*(nullBernsteinScale m:ℝ))*nullMonomialRect n m f x y := by
  rw [casteljauRect_swap]
  unfold casteljauRect nullBernsteinControlRect
  calc
    _ = casteljau m (fun j=>(nullBernsteinScale n:ℝ)*
        (∑ k∈range (n+1), (nullBernsteinControl m (f k) j:ℝ)*x^k)) y := by
      apply casteljau_congr
      intro j _
      exact casteljau_control n _ x
    _ = (nullBernsteinScale n:ℝ)*∑ k∈range (n+1),
        x^k*casteljau m (fun j=>(nullBernsteinControl m (f k) j:ℝ)) y := by
      rw [casteljau_scale,casteljau_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      have h := casteljau_scale m (fun j=>(nullBernsteinControl m (f k) j:ℝ)) (x^k) y
      simpa only [mul_comm (x^k)] using h
    _ = _ := by
      simp_rw [casteljau_control]
      unfold nullMonomialRect
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      ring

/-- A successful integer Bernstein check certifies the original
monomial polynomial, with its exact denominator scale. -/
theorem schurMonomialRectCheck_sound {d n m : ℕ} {f : ℕ→ℕ→ℤ}
    (h : schurBernsteinRectCheck d n m (nullBernsteinControlRect n m f)=true) {x y : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    0≤nullMonomialRect n m f x y := by
  have hh := schurBernsteinRectCheck_sound h hx hy
  rw [casteljauRect_control] at hh
  exact nonneg_of_mul_nonneg_right hh (mul_pos (Nat.cast_pos.mpr (nullBernsteinScale_pos n))
    (Nat.cast_pos.mpr (nullBernsteinScale_pos m)))

end Response.SATSign
