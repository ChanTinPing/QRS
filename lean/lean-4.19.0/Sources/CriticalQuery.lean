module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section

/-!
# Critical query: a quantitative hidden-completion bridge

This is the normalized real-valued version of the completion-count argument
in `QueryProjection.lean`. The visible law may already be conditioned on
all fully visible forbidden patterns. Given a visible outcome, two replicas
use independent copies of the **hidden** variables, not independent copies
of the visible outcome.

A relative bound on the common-visible two-replica acceptance probability
implies total variation control of the visible law after full conditioning.
The graph-specific estimate on this probability is not assumed proven here.
-/

namespace JSP960.CriticalQuery

noncomputable section

open scoped BigOperators

universe u v

variable {α : Type u}

/-- A finite probability law as its nonnegative, normalized mass table. -/
structure FiniteLaw (α : Type u) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- Two finite mass tables differ by at most `ε` on every single event. -/
def EventTVBound (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ s : Finset α, |(∑ a ∈ s, p a) - (∑ a ∈ s, q a)| ≤ ε

/-- Errors add when an intermediate finite reference is eliminated. -/
theorem eventTVBound_triangle {p q r : α → ℝ} {ε η : ℝ}
    (hpq : EventTVBound p q ε) (hqr : EventTVBound q r η) :
    EventTVBound p r (ε + η) := by
  intro s
  have hsum : (∑ a ∈ s, p a) - (∑ a ∈ s, r a) =
    ((∑ a ∈ s, p a) - (∑ a ∈ s, q a)) +
    ((∑ a ∈ s, q a) - (∑ a ∈ s, r a)) := by ring
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add (hpq s) (hqr s))

variable [Fintype α]

/-- Read a deterministic query from a finite mass table. -/
def pushMass {γ : Type v} [DecidableEq γ] (f : α → γ) (p : α → ℝ) (y : γ) : ℝ :=
  ∑ x, if f x = y then p x else 0

theorem eventMass_pushMass {γ : Type v} [DecidableEq γ]
    (f : α → γ) (p : α → ℝ) (s : Finset γ) :
    (∑ y ∈ s, pushMass f p y) = ∑ x ∈ Finset.univ.filter (fun x => f x ∈ s), p x := by
  rw [Finset.sum_filter]
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [eq_comm] using (Finset.sum_ite_eq' s (f x) (fun _ => p x))

/-- Real-valued finite event-TV contraction, matching the integer statement
in `QueryProjection`. It can be applied to any further deterministic mask. -/
theorem eventTVBound_pushMass {γ : Type v} [Fintype γ] [DecidableEq γ]
    {p q : α → ℝ} {ε : ℝ} (h : EventTVBound p q ε) (f : α → γ) :
    EventTVBound (pushMass f p) (pushMass f q) ε := by
  intro s
  rw [eventMass_pushMass, eventMass_pushMass]
  exact h (Finset.univ.filter (fun x => f x ∈ s))

/-- Mean of a visible likelihood under the unconditioned visible law. -/
def mean (p : FiniteLaw α) (w : α → ℝ) : ℝ :=
  ∑ a, p.mass a * w a

/-- The pointwise visible mass after conditioning with likelihood `w`. -/
def tiltedMass (p : FiniteLaw α) (w : α → ℝ) (a : α) : ℝ :=
  p.mass a * w a / mean p w

/-- Squared L² error of the normalized likelihood against the old marginal. -/
def chiSq (p : FiniteLaw α) (w : α → ℝ) : ℝ :=
  ∑ a, p.mass a * (w a / mean p w - 1) ^ 2

theorem tiltedMass_sum (p : FiniteLaw α) (w : α → ℝ) (hm : mean p w ≠ 0) :
    ∑ a, tiltedMass p w a = 1 := by
  simp only [tiltedMass, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← mean, mul_inv_cancel₀ hm]

theorem tiltedMass_nonneg (p : FiniteLaw α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : 0 < mean p w) (a : α) :
    0 ≤ tiltedMass p w a :=
  div_nonneg (mul_nonneg (p.nonneg a) (hw a)) hm.le

private theorem abs_partial_sum_le_half {f : α → ℝ} (h : ∑ a, f a = 0)
    (s : Finset α) : |∑ a ∈ s, f a| ≤ (∑ a, |f a|) / 2 := by
  classical
  have hs := Finset.sum_add_sum_compl s f
  rw [h] at hs
  have hc : ∑ a ∈ sᶜ, f a = -(∑ a ∈ s, f a) := by linarith
  have hbound : |∑ a ∈ s, f a| + |∑ a ∈ sᶜ, f a| ≤ ∑ a, |f a| := by
    rw [← Finset.sum_add_sum_compl s (fun a => |f a|)]
    exact add_le_add (Finset.abs_sum_le_sum_abs f s) (Finset.abs_sum_le_sum_abs f sᶜ)
  rw [hc, abs_neg] at hbound
  linarith

private theorem weighted_abs_le_sqrt (p : FiniteLaw α) (f : α → ℝ) :
    (∑ a, p.mass a * |f a|) ≤ √(∑ a, p.mass a * f a ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => √(p.mass a)) (fun a => √(p.mass a) * |f a|)
  have ha : ∀ a, √(p.mass a) * (√(p.mass a) * |f a|) = p.mass a * |f a| := by
    intro a
    rw [← mul_assoc, ← sq, Real.sq_sqrt (p.nonneg a)]
  have hb : ∀ a, (√(p.mass a) * |f a|) ^ 2 = p.mass a * f a ^ 2 := by
    intro a
    rw [mul_pow, Real.sq_sqrt (p.nonneg a), sq_abs]
  simp only [ha, hb, fun a => Real.sq_sqrt (p.nonneg a), p.total, one_mul] at h
  have h₁ : 0 ≤ ∑ a, p.mass a * |f a| :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (abs_nonneg _))
  have h₂ : 0 ≤ ∑ a, p.mass a * f a ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  exact (Real.le_sqrt h₁ h₂).mpr h

/-- Sharp factor one-half from zero total centered mass, followed by
Cauchy–Schwarz against the original probability law. -/
theorem eventTVBound_tilted_chiSq (p : FiniteLaw α) (w : α → ℝ)
    (hm : 0 < mean p w) :
    EventTVBound (tiltedMass p w) p.mass (√(chiSq p w) / 2) := by
  intro s
  let d := fun a => tiltedMass p w a - p.mass a
  have hz : ∑ a, d a = 0 := by
    simp only [d, Finset.sum_sub_distrib, tiltedMass_sum p w hm.ne', p.total, sub_self]
  have hd : ∀ a, d a = p.mass a * (w a / mean p w - 1) := by
    intro a
    simp only [d, tiltedMass, mul_sub, mul_one, mul_div_assoc]
  rw [← Finset.sum_sub_distrib]
  change |∑ a ∈ s, d a| ≤ √(chiSq p w) / 2
  calc
    |∑ a ∈ s, d a| ≤ (∑ a, |d a|) / 2 := abs_partial_sum_le_half hz s
    _ = (∑ a, p.mass a * |w a / mean p w - 1|) / 2 := by
      simp only [hd, abs_mul, fun a => abs_of_nonneg (p.nonneg a)]
    _ ≤ √(chiSq p w) / 2 :=
      div_le_div_of_nonneg_right (weighted_abs_le_sqrt p _) (by norm_num)

/-- The replica ratio minus one equals the squared normalized L² error. -/
theorem chiSq_eq_ratio (p : FiniteLaw α) (w : α → ℝ) (hm : mean p w ≠ 0) :
    chiSq p w = (∑ a, p.mass a * w a ^ 2) / (mean p w) ^ 2 - 1 := by
  unfold chiSq
  have hpt : ∀ a, p.mass a * (w a / mean p w - 1) ^ 2 =
    p.mass a * w a ^ 2 * ((mean p w) ^ 2)⁻¹
      - (p.mass a * w a) * (2 * (mean p w)⁻¹) + p.mass a := by
    intro a
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [p.total]
  change (mean p (fun a => w a ^ 2)) * ((mean p w) ^ 2)⁻¹
    - mean p w * (2 * (mean p w)⁻¹) + 1 =
      (mean p (fun a => w a ^ 2)) / (mean p w) ^ 2 - 1
  have hcancel : mean p w * (2 * (mean p w)⁻¹) = 2 := by
    rw [mul_comm 2, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rw [hcancel, div_eq_mul_inv]
  ring

variable {β : Type v} [Fintype β]

/-- Conditional acceptance probability of the hidden variables. -/
def completion (q : FiniteLaw β) (ok : α → β → Bool) (a : α) : ℝ :=
  ∑ b, if ok a b then q.mass b else 0

/-- The acceptance probability with one visible and one hidden draw. -/
def oneReplica (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) : ℝ :=
  mean p (completion q ok)

/-- Summing accepted joint product masses gives the one-copy normalizer. -/
theorem oneReplica_eq_joint
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) :
    oneReplica p q ok = ∑ a, ∑ b, if ok a b then p.mass a * q.mass b else 0 := by
  unfold oneReplica mean completion
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : ok a b <;> simp [hb]

/-- The probability that both hidden copies pass on the same visible draw. -/
def twoReplicas (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) : ℝ :=
  ∑ a, p.mass a * ∑ b, ∑ c, if ok a b && ok a c then q.mass b * q.mass c else 0

theorem twoReplicas_eq_secondMoment
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) :
    twoReplicas p q ok = ∑ a, p.mass a * (completion q ok a) ^ 2 := by
  unfold twoReplicas
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [completion, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  cases hb : ok a b <;> cases hc : ok a c <;> simp [hb, hc]

/-- The exact quantitative criterion for erasing hidden constraints:
if using the **same visible outcome** and independent hidden copies costs
at most `(1+δ)` times the squared one-copy probability, their tilt changes
the visible law by at most `sqrt δ / 2`. No lower bound uniform in graph
size on the one-copy probability is required beyond positivity. -/
theorem eventTVBound_of_twoReplicas
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) (δ : ℝ)
    (hm : 0 < oneReplica p q ok)
    (h₂ : twoReplicas p q ok ≤ (1 + δ) * (oneReplica p q ok) ^ 2) :
    EventTVBound (tiltedMass p (completion q ok)) p.mass (√δ / 2) := by
  have hχ : chiSq p (completion q ok) ≤ δ := by
    rw [chiSq_eq_ratio p (completion q ok) hm.ne', ← twoReplicas_eq_secondMoment]
    have hμ : 0 < (oneReplica p q ok) ^ 2 := by positivity
    have hratio := (div_le_iff₀ hμ).mpr h₂
    change twoReplicas p q ok / (oneReplica p q ok) ^ 2 - 1 ≤ δ
    linarith
  intro s
  exact (eventTVBound_tilted_chiSq p (completion q ok) hm s).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hχ) (by norm_num))

/-- Construct the mass of a visible atom by summing all accepted joint
product masses and dividing by the probability of acceptance. -/
def visibleConditionalMass (p : FiniteLaw α) (q : FiniteLaw β)
    (ok : α → β → Bool) (a : α) : ℝ :=
  (∑ b, if ok a b then p.mass a * q.mass b else 0) / oneReplica p q ok

theorem visibleConditionalMass_eq_tiltedMass
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) :
    visibleConditionalMass p q ok = tiltedMass p (completion q ok) := by
  funext a
  change (∑ b, if ok a b then p.mass a * q.mass b else 0) /
      mean p (completion q ok) =
    p.mass a * completion q ok a / mean p (completion q ok)
  congr 1
  rw [completion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : ok a b <;> simp [hb]

/-- End-to-end comparison of the actual visible marginal of the conditioned
product law with its original visible law. -/
theorem conditionalVisibleTV_of_twoReplicas
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) (δ : ℝ)
    (hm : 0 < oneReplica p q ok)
    (h₂ : twoReplicas p q ok ≤ (1 + δ) * (oneReplica p q ok) ^ 2) :
    EventTVBound (visibleConditionalMass p q ok) p.mass (√δ / 2) := by
  rw [visibleConditionalMass_eq_tiltedMass]
  exact eventTVBound_of_twoReplicas p q ok δ hm h₂

/-- The whole product mass table after imposing the joint condition. -/
def conditionedJointMass (p : FiniteLaw α) (q : FiniteLaw β)
    (ok : α → β → Bool) (z : α × β) : ℝ :=
  (if ok z.1 z.2 then p.mass z.1 * q.mass z.2 else 0) / oneReplica p q ok

theorem conditionedJointMass_visible
    [DecidableEq α] (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) :
    pushMass Prod.fst (conditionedJointMass p q ok) = visibleConditionalMass p q ok := by
  funext a
  unfold pushMass
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [conditionedJointMass, visibleConditionalMass, div_eq_mul_inv, Finset.sum_mul]

/-- Glue the whole-block comparison and the hidden-erasure estimate. The
whole-block reference may use an already conditioned visible base law.
An application must supply both substantive graph-specific hypotheses. -/
theorem visibleQueryTV_of_wholeBlock_and_replica
    [DecidableEq α] (truth : α × β → ℝ)
    (p : FiniteLaw α) (q : FiniteLaw β) (ok : α → β → Bool) (ε δ : ℝ)
    (hblock : EventTVBound truth (conditionedJointMass p q ok) ε)
    (hm : 0 < oneReplica p q ok)
    (h₂ : twoReplicas p q ok ≤ (1 + δ) * (oneReplica p q ok) ^ 2) :
    EventTVBound (pushMass Prod.fst truth) p.mass (ε + √δ / 2) := by
  have hquery := eventTVBound_pushMass hblock Prod.fst
  rw [conditionedJointMass_visible] at hquery
  exact eventTVBound_triangle hquery (conditionalVisibleTV_of_twoReplicas p q ok δ hm h₂)

end

end JSP960.CriticalQuery
