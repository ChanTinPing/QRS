module

public import SATTaggedCorrection
@[expose] public section

/-! Convert a full vertical point slate and two neighboring x-knots
to a uniform (x,y)-certificate for a fixed, measurable affine price.
No minimization over different dual directions enters here. -/
noncomputable section
namespace Response.SATSign.Tagged
open Set Finset

theorem interpolate_inner (P K : ℝ → ℝ) (A B C : ℕ → ℝ) (r N : ℕ)
    {x L H l : ℝ}
    (hn : 0 < N)
    (hk : ∀ i ∈ range r, 0 ≤ A i+B i*K (1-x^2)-C i*(1-x^2)^2)
    (hu : (∑ i ∈ range r, (A i+B i*K (1-x^2)-C i*(1-x^2)^2)) ≤ H)
    (ht : ∀ k ≤ N, l ≤ node (envelope P K A B C r) x ((k:ℝ)/N) L)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    l - (2*max L 0 + 10*H)/(8*(N:ℝ)^2) ≤ node (envelope P K A B C r) x y L := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  obtain ⟨k,hkN,hv⟩ := uniformSegment N hn hy
  let p := (k:ℝ)/N
  let q := ((k+1:ℕ):ℝ)/N
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨by unfold p; positivity,
    (div_le_one hN).2 (by exact_mod_cast hkN.le)⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨by unfold q; positivity,
    (div_le_one hN).2 (by exact_mod_cast hkN)⟩
  have hd : q-p = 1/(N:ℝ) := by unfold q p;push_cast;ring
  have h₀ : 0 < q-p := by rw [hd]; positivity
  let a := (q-y)/(q-p)
  let b := (y-p)/(q-p)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hv.2) h₀.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hv.1) h₀.le
  have hab : a+b=1 := by unfold a b;field_simp;ring
  have he : a*p+b*q=y := by unfold a b;field_simp;ring
  have h := inner_chord P K A B C r hp hq ha hb hab hk hu (ht k hkN.le) (ht (k+1) hkN)
  rw [min_self,he,hd] at h
  refine le_trans (sub_le_sub_left ?_ l) h
  have hH := (sum_nonneg hk).trans hu
  field_simp
  linarith only [hH]

theorem price_chord {ι : Type*} (I : Finset ι) (w : ι → ℝ) (n : ι → ℕ)
    {x y z a b : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (he : z=a*x+b*y) :
    a*highPoly I w n (1-x)+b*highPoly I w n (1-y)-highPoly I w n (1-z) ≤
      a*b*(y-x)^2/2 * highCurvature I w n (1-x) := by
  have h := highPoly_chord I w n (sub_nonneg.2 hy)
    (sub_le_sub_left hxy 1) hb ha (by linarith only [hab])
  rw [show b*(1-y)+a*(1-x) = 1-z by linarith only [hab,he],
    show 1-x-(1-y)=y-x by ring,mul_comm b a] at h
  rw [add_comm (a*_) (b*_)]
  exact h

theorem charged_pair {ι σ : Type*} (I : Finset ι) (w : ι → ℝ) (n : ι → ℕ)
    (J : Finset σ) (v : σ → ℝ) (m : σ → ℕ) (A B C : ℕ → ℝ) (r : ℕ)
    {x y z t L R a b l u H : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : z^2 = a*x^2+b*y^2) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hB : ∀ i ∈ range r, 0 ≤ B i) (hC : ∀ i ∈ range r, 0 ≤ C i)
    (hH : highCurvature I w n (1-x^2)+highCurvature J v m (1-x^2)*
      (∑ i ∈ range r, B i/((i:ℝ)+2)) ≤ H)
    (hl : l ≤ node (envelope (highPoly I w n) (highPoly J v m) A B C r) x t L)
    (hr : u ≤ node (envelope (highPoly I w n) (highPoly J v m) A B C r) y t R) :
    min l u - max (L-R) 0 * (y^2-x^2)/4 - H*(y^2-x^2)^2/8 ≤
      node (envelope (highPoly I w n) (highPoly J v m) A B C r) z t (a*L+b*R) := by
  have h₁ := pow_le_pow_left₀ hx.le hxy 2
  have h₂ : y^2 ≤ 1 := pow_le_one₀ hy.le hy1
  have h₃ := sub_nonneg.2 (h₁.trans h₂)
  have h₄ : 0 ≤ highCurvature I w n (1-x^2) :=
    sum_nonneg fun _ _ => by positivity
  have h₅ : 0 ≤ highCurvature J v m (1-x^2) :=
    sum_nonneg fun _ _ => by positivity
  have h₆ : 0 ≤ (∑ i ∈ range r, B i/((i:ℝ)+2)) :=
    sum_nonneg fun i hi => div_nonneg (hB i hi) (by positivity)
  exact outer_chord ha hb hab hx hy hz ht.1 he hxy
    ((add_nonneg h₄ (mul_nonneg h₅ h₆)).trans hH)
    ((separable_chord _ _ A B C r ht ha hb hab hB hC h₅ he
      (price_chord I w n h₁ h₂ ha hb hab he)
      (price_chord J v m h₁ h₂ ha hb hab he)).trans
        (mul_le_mul_of_nonneg_left hH (by positivity))) hl hr

#print axioms interpolate_inner
#print axioms charged_pair
end Response.SATSign.Tagged
