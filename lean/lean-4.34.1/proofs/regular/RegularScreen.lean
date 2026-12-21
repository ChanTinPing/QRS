module

public import Response.Regular.Factorial
@[expose] public section

/-!
# Screening forbidden cycles before conditioning

The finite space may include one or two distinguished assignments.
Mixed factorial moments are needed only before screening. At fixed
cutoff all the forbidden coordinates are set to zero in the joint
Poisson law. The cost of the other restrictions enters through an
unweighted-in-the-counts first moment, so no factorial moments of the
discarded configurations are needed.
-/

noncomputable section
namespace Response.Regular
open Finset Filter Real
open scoped Classical Topology

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {l : Filter ℕ}
    (w : (n : ℕ) → Ω n → ℝ) (hw : ∀ n ω, 0 ≤ w n ω)

private theorem zero_atom (b : ℕ → ℝ) (J : ℕ) :
    atom (fun i : Fin J => b i) (fun _ => 0) = exp (-(∑ i ∈ range J, b i)) := by
  rw [← Fin.sum_univ_eq_sum_range, ← sum_neg_distrib, exp_sum]
  simp [atom, poissonAtom]

private theorem clear_iff {J : ℕ} (f : ℕ → ℕ) :
    (fun i : Fin J => f i) = (fun _ => 0) ↔ ∀ i < J, f i = 0 := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    exact funext fun i => h i i.isLt

variable {m : ℕ} (X : (n : ℕ) → Ω n → Fin m → ℕ)
    (Z : (n : ℕ) → Ω n → ℕ → ℕ) (keep : (n : ℕ) → Ω n → Prop)
    (r : Fin m → ℝ) (b : ℕ → ℝ) {A : ℝ} (hb : HasSum b A)
    (mom : ∀ J : ℕ, FactorialLimits w
      (fun n ω => Sum.elim (X n ω) (fun i : Fin J => Z n ω i))
      (Sum.elim r (fun i : Fin J => b i)) l)

include hw mom in
/-- Fixed observed counts and no forbidden count below the cutoff. -/
theorem screen_finite (x : Fin m → ℕ) (J : ℕ) :
    Tendsto (fun n => cell (fun ω => if ∀ i < J, Z n ω i = 0 then w n ω else 0)
      (X n) x) l (𝓝 (exp (-(∑ i ∈ range J, b i)) * atom r x)) := by
  have h := joint_points w _ hw _ (mom J) (Sum.elim x (fun _ => 0))
  have ha : atom (Sum.elim r (fun i : Fin J => b i)) (Sum.elim x (fun _ => 0)) =
      exp (-(∑ i ∈ range J, b i)) * atom r x := by
    rw [← zero_atom, mul_comm]
    unfold atom
    rw [Fintype.prod_sum_type]
    rfl
  rw [ha] at h
  refine h.congr fun n => sum_congr rfl fun ω _ => ?_
  have he : Sum.elim (X n ω) (fun i : Fin J => Z n ω i) =
      Sum.elim x (fun _ => 0) ↔ X n ω = x ∧ ∀ i < J, Z n ω i = 0 := by
    rw [← clear_iff]
    constructor
    · intro e
      exact ⟨funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
    · rintro ⟨e,f⟩
      rw [e,f]
  simp only [he, ite_and]

include hw hb mom in
/-- The extra restrictions may discard some configurations with no
forbidden cycles. Only their total weight needs a cutoff bound. -/
theorem screen_limit (hkeep : ∀ n ω, keep n ω → ∀ i, Z n ω i = 0)
    (tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ n in l,
      (∑ ω, if (∀ i < J, Z n ω i = 0) ∧ ¬keep n ω then w n ω else 0) < ε)
    (x : Fin m → ℕ) :
    Tendsto (fun n => cell (fun ω => if keep n ω then w n ω else 0) (X n) x)
      l (𝓝 (exp (-A) * atom r x)) := by
  have hc := ((continuous_exp.tendsto (-A)).comp hb.tendsto_sum_nat.neg).mul_const (atom r x)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨v,huv,hv⟩ := exists_between hu
    obtain ⟨J,hJ,hsmall⟩ := ((hc.eventually (lt_mem_nhds hv)).and
      (tail (v-u) (sub_pos.mpr huv))).exists
    have hlim := screen_finite w hw X Z r b mom x J
    filter_upwards [hlim.eventually (lt_mem_nhds hJ), hsmall] with n hn hs
    have hle : cell (fun ω => if ∀ i < J, Z n ω i = 0 then w n ω else 0) (X n) x ≤
        cell (fun ω => if keep n ω then w n ω else 0) (X n) x +
        (∑ ω, if (∀ i < J, Z n ω i = 0) ∧ ¬keep n ω then w n ω else 0) := by
      unfold cell
      rw [← sum_add_distrib]
      refine sum_le_sum fun ω _ => ?_
      dsimp only
      rw [ite_and]
      split_ifs <;> linarith only [hw n ω]
    linarith only [hn,hs,hle]
  · intro u hu
    obtain ⟨J,hJ⟩ := (hc.eventually (gt_mem_nhds hu)).exists
    filter_upwards [(screen_finite w hw X Z r b mom x J).eventually (gt_mem_nhds hJ)] with n hn
    refine lt_of_le_of_lt (sum_le_sum fun ω _ => ?_) hn
    by_cases h : keep n ω
    · have hJ' : ∀ i < J, Z n ω i = 0 := fun i _ => hkeep n ω h i
      simp only [ite_eq_left h, ite_eq_left hJ', le_refl]
    · simp only [h, ite_false]
      split_ifs <;> first | exact hw n ω | exact le_rfl

#print axioms screen_finite
#print axioms screen_limit
include hw hb in
/-- For the two-replica upper bound, take the forbidden coordinate to
count cycles excluded in at least one replica. There is no tail input
and no requirement to keep every configuration passing the tests. -/
theorem screen_upper
    (moments : ∀ J : ℕ, FactorialLimits w (fun n ω (i : Fin J) => Z n ω i)
      (fun i : Fin J => b i) l)
    (hkeep : ∀ n ω, keep n ω → ∀ i, Z n ω i = 0) :
    ∀ u > exp (-A), ∀ᶠ n in l, (∑ ω, if keep n ω then w n ω else 0) < u := by
  intro u hu
  have hc := (continuous_exp.tendsto (-A)).comp hb.tendsto_sum_nat.neg
  obtain ⟨J,hJ⟩ := (hc.eventually (gt_mem_nhds hu)).exists
  have h := joint_points w _ hw _ (moments J) (fun _ => 0)
  rw [zero_atom] at h
  filter_upwards [h.eventually (gt_mem_nhds hJ)] with n hn
  refine lt_of_le_of_lt (sum_le_sum fun ω _ => ?_) hn
  by_cases hk : keep n ω
  · have hz := (clear_iff (J := J) (Z n ω)).mpr (fun i _ => hkeep n ω hk i)
    simp only [ite_eq_left hk, ite_eq_left hz, le_refl]
  · rw [ite_eq_right hk]
    split
    · exact hw _ _
    · exact le_rfl

/-- A bound of order reciprocal cutoff, plus a vanishing cost for the
other restrictions, suffices. The two limits are taken in order. -/
theorem screen_tail_of_bound (C : ℝ) (err : ℕ → ℝ)
    (herr : Tendsto err l (𝓝 0))
    (hbound : ∀ᶠ J : ℕ in atTop, ∀ᶠ n in l,
      (∑ ω, if (∀ i < J, Z n ω i = 0) ∧ ¬keep n ω then w n ω else 0) ≤
        C / (J : ℝ) + err n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ᶠ n in l,
      (∑ ω, if (∀ i < J, Z n ω i = 0) ∧ ¬keep n ω then w n ω else 0) < ε := by
  intro ε hε
  have hC : Tendsto (fun J : ℕ => C / (J : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  filter_upwards [hbound, hC.eventually (gt_mem_nhds hε)] with J hJ hlt
  filter_upwards [hJ, herr.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with n hn h
  exact hn.trans_lt ((lt_sub_iff_add_lt').mp h)

#print axioms screen_upper
#print axioms screen_tail_of_bound

end Response.Regular
