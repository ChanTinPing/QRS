module

public import BookPrivateCavity
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set
open scoped BigOperators

variable {E T : Type*} [DecidableEq T]

noncomputable def Catalog.depthHit (C : Catalog (E := E) (T := T)) :
    ℕ → E → T → ℝ → ℝ
  | 0 => fun _ _ _ => 0
  | n+1 => fun e a t => ∫ x in (0 : ℝ)..t,
      C.omit (C.depthHit n) (C.left e a) a x * C.omit (C.depthHit n) (C.right e a) a x

theorem continuous_omit (C : Catalog (E := E) (T := T))
    (f : E → T → ℝ → ℝ) (hf : ∀ e a, Continuous (f e a)) (e : E) (a : T) :
    Continuous (C.omit f e a) := by
  unfold Catalog.omit
  exact continuous_finsetProd _ fun j _ => continuous_const.sub (hf e j)

theorem depthHit_continuous (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e a, Continuous (C.depthHit n e a) := by
  induction n with
  | zero => exact fun _ _ => continuous_const
  | succ n ih =>
    intro e a
    exact continuous_iff_continuousAt.mpr fun x =>
      (((continuous_omit C _ ih _ _).mul
        (continuous_omit C _ ih _ _)).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

theorem omit_bounds (C : Catalog (E := E) (T := T)) (f : E → T → ℝ → ℝ)
    (t : ℝ) (hf : ∀ e a, 0 ≤ f e a t ∧ f e a t ≤ 1) (e : E) (a : T) :
    0 ≤ C.omit f e a t ∧ C.omit f e a t ≤ 1 := by
  unfold Catalog.omit
  exact ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hf e j).2,
    Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hf e j).2) (fun j _ => by linarith [(hf e j).1])⟩

theorem depthHit_bounds (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e a t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ C.depthHit n e a t ∧ C.depthHit n e a t ≤ t := by
  induction n with
  | zero => exact fun e a t ht => ⟨le_rfl, ht.1⟩
  | succ n ih =>
    intro e a t ht
    dsimp [Catalog.depthHit]
    have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) t) (b : E) :
        ∀ j, 0 ≤ C.depthHit n b j x ∧ C.depthHit n b j x ≤ 1 := by
      intro j
      have h := ih b j x ⟨hx.1, hx.2.trans ht.2⟩
      exact ⟨h.1, h.2.trans (hx.2.trans ht.2)⟩
    have hc (b : E) := continuous_omit C _ (depthHit_continuous C n) b a
    refine ⟨integral_nonneg ht.1 fun x hx => mul_nonneg
      (omit_bounds C _ x (fun b => hm x hx b) _ _).1
      (omit_bounds C _ x (fun b => hm x hx b) _ _).1, ?_⟩
    have hcomp := integral_mono_on (μ := volume) ht.1 (((hc (C.left e a)).mul (hc (C.right e a))).intervalIntegrable (0 : ℝ) t)
      intervalIntegrable_const (fun x hx => (mul_le_mul_of_nonneg_right
        (omit_bounds C _ x (fun b => hm x hx b) (C.left e a) a).2
        (omit_bounds C _ x (fun b => hm x hx b) (C.right e a) a).1).trans (by simpa only [one_mul] using
        (omit_bounds C _ x (fun b => hm x hx b) (C.right e a) a).2))
    simpa [intervalIntegral.integral_const] using hcomp

/-- A product of numbers in [0,1] cannot amplify telescoping errors. -/
theorem abs_prod_sub_prod_le (s : Finset T) (f g : T → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1) :
    |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| ≤ ∑ j ∈ s, |f j - g j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ j ∈ s, g j := Finset.prod_nonneg fun j hj => (hgs j hj).1
    have hprod1 : (∏ j ∈ s, g j) ≤ 1 := Finset.prod_le_one₀
      (fun j hj => (hgs j hj).1) (fun j hj => (hgs j hj).2)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = |(f a - g a) * (∏ j ∈ s, g j) + f a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| := by
        congr 1
        ring
      _ ≤ |(f a - g a) * (∏ j ∈ s, g j)| + |f a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| :=
        abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hprod0, abs_of_nonneg hfa.1]
        gcongr
        · exact mul_le_of_le_one_right (abs_nonneg _) hprod1
        · exact (mul_le_of_le_one_left (abs_nonneg _) hfa.2).trans (ih hfs hgs)

theorem omit_abs_diff_le (C : Catalog (E := E) (T := T))
    (f g : E → T → ℝ → ℝ) (t δ : ℝ)
    (hf : ∀ e a, 0 ≤ f e a t ∧ f e a t ≤ 1)
    (hg : ∀ e a, 0 ≤ g e a t ∧ g e a t ≤ 1)
    (hd : ∀ e a, |f e a t - g e a t| ≤ δ) (e : E) (a : T) :
    |C.omit f e a t - C.omit g e a t| ≤ ((C.offers e).erase a).card * δ := by
  unfold Catalog.omit
  refine (abs_prod_sub_prod_le _ _ _
    (fun j _ => ⟨sub_nonneg.mpr (hf e j).2, by linarith [(hf e j).1]⟩)
    (fun j _ => ⟨sub_nonneg.mpr (hg e j).2, by linarith [(hg e j).1]⟩)).trans ?_
  calc
    _ ≤ ∑ j ∈ (C.offers e).erase a, δ := Finset.sum_le_sum fun j _ => by
      rw [show 1 - f e j t - (1 - g e j t) = -(f e j t - g e j t) by ring, abs_neg]
      exact hd e j
    _ = _ := by simp [nsmul_eq_mul]

theorem mul_abs_diff_le {a b c d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) : |a * b - c * d| ≤ |a - c| + |b - d| := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hd]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd')
    (mul_le_of_le_one_left (abs_nonneg _) ha')


theorem paired_lipschitz (C : Catalog (E := E) (T := T))
    (f g : E → T → ℝ → ℝ) (t B δ : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ e, (C.offers e).card ≤ B)
    (hf : ∀ e a, 0 ≤ f e a t ∧ f e a t ≤ 1)
    (hg : ∀ e a, 0 ≤ g e a t ∧ g e a t ≤ 1)
    (hd : ∀ e a, |f e a t - g e a t| ≤ δ) (e : E) (a : T) :
    |C.omit f (C.left e a) a t * C.omit f (C.right e a) a t -
       C.omit g (C.left e a) a t * C.omit g (C.right e a) a t| ≤ 2 * B * δ := by
  have hL := omit_bounds C f t hf (C.left e a) a
  have hR := omit_bounds C g t hg (C.right e a) a
  have hbound (b : E) : |C.omit f b a t - C.omit g b a t| ≤ B * δ := by
    refine (omit_abs_diff_le C f g t δ hf hg hd b a).trans ?_
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Finset.card_erase_le).trans (hB b)) hδ
  have hsum := add_le_add (hbound (C.left e a)) (hbound (C.right e a))
  exact (mul_abs_diff_le hL.1 hL.2 hR.1 hR.2).trans (by linarith)

theorem integral_nat_monomial (n : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, x ^ n) = t ^ (n + 1) / (n + 1 : ℝ) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1 : ℝ)) (x ^ n) x := by
    convert ((hasDerivAt_id x).pow (n + 1)).div_const (n + 1 : ℝ) using 1
    · rfl
    · simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_id.pow n).intervalIntegrable (0 : ℝ) t)
  simpa using hi

/-- Factorial decay with the depth for finite independent private survival
recursion. No small branching hypothesis is necessary at a fixed cutoff. -/
theorem successive_depthHit_le (C : Catalog (E := E) (T := T))
    {B : ℝ} (hnB : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) (n : ℕ) :
    ∀ e a t, t ∈ Icc (0 : ℝ) 1 →
      |C.depthHit (n + 1) e a t - C.depthHit n e a t| ≤
        (2 * B) ^ n * t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  induction n with
  | zero =>
    intro e a t ht
    have hb := depthHit_bounds C 1 e a t ht
    simpa [show C.depthHit 0 e a t = 0 from rfl, abs_of_nonneg hb.1] using hb.2
  | succ n ih =>
    intro e a t ht
    let delta (x : ℝ) : ℝ := (2 * B)^n * x^(n+1) / (Nat.factorial (n+1) : ℝ)
    let ff (x : ℝ) := C.omit (C.depthHit (n+1)) (C.left e a) a x *
      C.omit (C.depthHit (n+1)) (C.right e a) a x
    let gg (x : ℝ) := C.omit (C.depthHit n) (C.left e a) a x *
      C.omit (C.depthHit n) (C.right e a) a x
    have hcc (j : ℕ) (b : E) := continuous_omit C _ (depthHit_continuous C j) b a
    have hcff : Continuous ff := (hcc _ _).mul (hcc _ _)
    have hcgg : Continuous gg := (hcc _ _).mul (hcc _ _)
    have hcdelta : Continuous delta := by unfold delta; fun_prop
    change |(∫ x in (0 : ℝ)..t, ff x) - ∫ x in (0 : ℝ)..t, gg x| ≤ _
    rw [← integral_sub (hcff.intervalIntegrable _ _) (hcgg.intervalIntegrable _ _)]
    calc
      _ ≤ ∫ x in (0 : ℝ)..t, |ff x - gg x| := by
        simpa [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f := fun x => ff x - gg x) ht.1)
      _ ≤ ∫ x in (0 : ℝ)..t, 2 * B * delta x := by
        apply integral_mono_on ht.1
          ((hcff.sub hcgg).abs.intervalIntegrable _ _) ((continuous_const.mul hcdelta).intervalIntegrable _ _)
        intro x hx
        have hxt : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
        have hb (m : ℕ) (e : E) (a : T) : 0 ≤ C.depthHit m e a x ∧ C.depthHit m e a x ≤ 1 := by
          have hh := depthHit_bounds C m e a x hxt
          exact ⟨hh.1, hh.2.trans hxt.2⟩
        apply paired_lipschitz _ _ _ _ _ _ (by dsimp [delta]; exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hx.1 _)) (Nat.cast_nonneg _)) hB
          (hb (n+1)) (hb n) _ e a
        intro e a
        exact ih e a x hxt
      _ = _ := by
        calc
          _ = ∫ x in (0 : ℝ)..t, ((2*B)^(n+1) / (Nat.factorial (n+1) : ℝ)) * x^(n+1) := by
            apply integral_congr
            intro x _
            unfold delta
            rw [pow_succ]
            ring
          _ = _ := by
            rw [intervalIntegral.integral_const_mul, integral_nat_monomial, Nat.factorial_succ (n+1), Nat.cast_mul]
            push_cast
            have hn : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
            have hf : (Nat.factorial (n+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n+1)).ne'
            field_simp [hn, hf]



end JSP960.BookPrivateCavity
