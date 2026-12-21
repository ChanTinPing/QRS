module

public import CriticalQueryTrueResidualForestChordBinomial
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {Ω : Type*}

theorem chord_factorial_moments_to_absence (O : Finset Ω) (w : Ω→ℝ) (Z : Ω→ℕ)
    (q m : ℕ) (p : ℝ) (err : ℕ→ℝ)
    (hw : ∀ x∈O,0≤w x) (hp : 0≤p) (hsmall : (q:ℝ)*p≤1/2)
    (hMom : ∀ j≤m+1, |forestExpect O w (fun x=>(Nat.choose (Z x) j:ℝ)) -
      (q.choose j:ℝ)*p^j|≤err j) :
    |forestExpect O w (fun x=>if Z x=0 then 1 else 0)-(1-p)^q|≤
      (∑ j ∈ range (m+2),err j)+3*((q:ℝ)*p)^(m+1) := by
  let s := fun j=>forestExpect O w (fun x=>(Nat.choose (Z x) j:ℝ))
  let t := fun j=>(q.choose j:ℝ)*p^j
  let A := ∑ j ∈ range (m+1),(-1:ℝ)^j*s j
  let B := chordBinomialPartial q p m
  let x := forestExpect O w (fun x=>if Z x=0 then 1 else 0)
  have hA : |x-A|≤s (m+1) := chord_absence_truncated_expectation O w Z m hw
  have hB : |B-(1-p)^q|≤2*((q:ℝ)*p)^(m+1) := chord_binomial_truncated q p m hp hsmall
  have hM : |A-B|≤∑ j ∈ range (m+1),err j := by
    unfold A B chordBinomialPartial
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    change |(-1:ℝ)^j*s j-(-1:ℝ)^j*t j|≤_
    rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hMom j ((mem_range.mp hj).le)
  have hTail : s (m+1)≤((q:ℝ)*p)^(m+1)+err (m+1) := by
    have hh := (abs_le.mp (hMom (m+1) le_rfl)).2
    have hchoose : (q.choose (m+1):ℝ)≤(q:ℝ)^(m+1) := by
      exact_mod_cast Nat.choose_le_pow q (m+1)
    have hpow : t (m+1)≤((q:ℝ)*p)^(m+1) := by
      unfold t
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp _)
    change s (m+1)-t (m+1)≤err (m+1) at hh
    linarith only [hh,hpow]
  calc
    _ = |(x-A)+(A-B)+(B-(1-p)^q)| := by congr 1; ring
    _ ≤ |x-A|+|A-B|+|B-(1-p)^q| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := by rw [sum_range_succ]; linarith only [hA,hB,hM,hTail]

theorem chord_common_factor_floor (q : ℕ) (p : ℝ) (hp1 : p≤1) (hsmall : (q:ℝ)*p≤1/2) :
    1/2≤(1-p)^q := by
  have h := one_add_mul_le_pow (a:= -p) (by linarith : (-2:ℝ)≤-p) q
  have he : (1-(q:ℝ)*p)≤(1-p)^q := by simpa [sub_eq_add_neg] using h
  linarith only [he,hsmall]

/-- Relative common nonedge factor from fixed-order factorial moments.
Collision error is charged separately: clean chords need not capture
collisions. This theorem does not presume independent true chord tests. -/
theorem chord_factorial_moments_to_relative (O : Finset Ω) (w : Ω→ℝ) (Z : Ω→ℕ)
    (q m : ℕ) (p : ℝ) (err : ℕ→ℝ) (r ec : ℝ)
    (hw : ∀ x∈O,0≤w x) (hp : 0≤p) (hp1 : p≤1) (hsmall : (q:ℝ)*p≤1/2)
    (hColl : |r-forestExpect O w (fun x=>if Z x=0 then 1 else 0)|≤ec)
    (hMom : ∀ j≤m+1, |forestExpect O w (fun x=>(Nat.choose (Z x) j:ℝ)) -
      (q.choose j:ℝ)*p^j|≤err j) :
    |r/(1-p)^q-1|≤2*(ec+(∑ j ∈ range (m+2),err j)+3*((q:ℝ)*p)^(m+1)) := by
  let b := (1-p)^q
  let x := forestExpect O w (fun x=>if Z x=0 then 1 else 0)
  let E := ec+(∑ j ∈ range (m+2),err j)+3*((q:ℝ)*p)^(m+1)
  have hb := chord_common_factor_floor q p hp1 hsmall
  change 1/2≤b at hb
  have hb0 : 0<b := by linarith
  have hh := chord_factorial_moments_to_absence O w Z q m p err hw hp hsmall hMom
  change |r-x|≤ec at hColl
  change |x-b|≤(∑ j ∈ range (m+2),err j)+3*((q:ℝ)*p)^(m+1) at hh
  have he : |r-b|≤E := by
    calc
      _ = |(r-x)+(x-b)| := by congr 1; ring
      _ ≤ |r-x|+|x-b| := abs_add_le _ _
      _ ≤ _ := by unfold E; linarith only [hColl,hh]
  have hE : 0≤E := (abs_nonneg _).trans he
  change |r/b-1|≤2*E
  rw [show r/b-1=(r-b)/b from by field_simp [hb0.ne'],abs_div,abs_of_pos hb0]
  apply (div_le_iff₀ hb0).mpr
  refine he.trans ?_
  calc
    _ = E*(1/2:ℝ)*2 := by ring
    _ ≤ E*b*2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hE) (by norm_num)
    _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample
