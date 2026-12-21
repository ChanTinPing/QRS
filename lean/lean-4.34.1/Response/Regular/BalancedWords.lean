module

public import Response.Regular.BalancedType
public import Response.Regular.HalfType
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J A : Type} [Fintype X] [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A]

theorem induced_domination (f : X → J → A) {p q : Probe.Law X}
    {L : ℝ} (h : ∀ x, p.w x ≤ L * q.w x) (a : A) :
    (inducedLaw f p).w a ≤ L * (inducedLaw f q).w a := by
  simp only [inducedLaw,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem induced_balanced (f : X → J → A) (rev : A → A) (p : Probe.Law X)
    (sym : ∀ a, (inducedLaw f p).w a = (inducedLaw f p).w (rev a)) (a : A) :
    ∑ x, p.w x * (portDiff f rev a x:ℝ) = 0 := by
  have e := (div_left_inj' (show (Fintype.card J:ℝ) ≠ 0 by positivity)).mp (sym a)
  simp only [portDiff,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib,e,sub_self]

theorem balanced_words (f : X → J → A) (rev : A → A) (p : Probe.Law X)
    (sym : ∀ a, (inducedLaw f p).w a = (inducedLaw f p).w (rev a))
    (inv : Function.Involutive rev) (z : X) (pos : 0 < p.w z) (o : A) (fixed : rev o = o) (blank : ∀ i, f z i = o)
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ {V E : Type} [Fintype V] [Fintype E],
    Fintype.card V = N → (E × Bool ≃ V × J) →
    ∃ (t : X → ℕ) (l : Probe.Law X), Typical V l t ∧
      (∀ x, p.w x ≤ exp η * l.w x ∧ l.w x ≤ exp η * p.w x) ∧
      Typical (E × Bool) (inducedLaw f l) (joinedCounts f t) ∧
      (∀ a, (inducedLaw f l).w (rev a) = (inducedLaw f l).w a) ∧
      ∃ u, Typical E (inducedLaw f l) u := by
  have b (a) : portDiff f rev a z = 0 := by
    have e : o = rev a ↔ o = a := by
      exact ⟨fun q => inv.injective (fixed.trans q),fun q => by rw [← q,fixed]⟩
    simp [portDiff,letterCounts,hist_sum,blank,e]
  filter_upwards [balanced_type _ _ p.nonneg p.total (induced_balanced f rev p sym)
    z pos b he,eventually_ge_atTop 1] with N g hN
  intro V E _ _ size φ
  subst N
  obtain ⟨t,l,typ,bal,ev,close⟩ := g
  have h := joined_type f (show Typical V l t from typ) φ
  have card : 0 < Fintype.card (E × Bool) := by
    rw [Fintype.card_congr φ,Fintype.card_prod]
    exact Nat.mul_pos hN Fintype.card_pos
  exact ⟨t,l,typ,close,h,symm_type h card (joined_symmetric f rev t bal),
    half_type h (joined_even ev blank)⟩

end Response.Regular
