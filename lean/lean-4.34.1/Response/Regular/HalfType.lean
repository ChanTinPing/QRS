module

public import Response.Regular.JoinedCounts
public import Mathlib.Algebra.Group.Nat.Even
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X J A V E : Type} [Fintype X] [Fintype J] [Fintype A] [DecidableEq A]
  [Fintype V] [Fintype E]

theorem half_type {l : Probe.Law A} {h : A → ℕ}
    (typ : Typical (E × Bool) l h) {z : A} (ev : ∀ a, a ≠ z → Even (h a)) :
    ∃ t, Typical E l t := by
  have n : (∑ a, h a) = Fintype.card E*2 := by
    have e : (∑ a, (h a:ℝ)) = Fintype.card E*(2:ℝ) := by
      simp only [typ _,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
        ← mul_sum,l.total,mul_one]
    exact_mod_cast e
  have other : Even (∑ a ∈ univ.erase z, h a) := by
    rw [even_iff_two_dvd]
    exact dvd_sum fun a ha => even_iff_two_dvd.mp (ev a (mem_erase.mp ha).1)
  have all (a : A) : Even (h a) := by
    by_cases q : a = z
    swap
    · exact ev a q
    subst a
    have k : Even (h z + ∑ a ∈ univ.erase z, h a) := by
      rw [add_sum_erase _ h (mem_univ z),n,mul_comm]
      exact even_two_mul _
    exact (Nat.even_add.mp k).mpr other
  choose t ht using all
  refine ⟨t,fun a => ?_⟩
  have b := typ a
  rw [ht,Fintype.card_prod,Fintype.card_bool] at b
  push_cast at b
  linarith only [b]

omit [Fintype A] in
theorem joined_even {f : X → J → A} {t : X → ℕ} {z : X} {o : A}
    (ev : ∀ x, x ≠ z → Even (t x)) (blank : ∀ i, f z i = o) (a : A) (ha : a ≠ o) :
    Even (joinedCounts f t a) := by
  rw [even_iff_two_dvd]
  refine dvd_sum fun x _ => ?_
  by_cases q : x = z
  · subst x
    simp [letterCounts,hist_sum,blank,ha.symm]
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (ev x q)) _

omit [DecidableEq A] in
theorem symm_type {l : Probe.Law A} {h : A → ℕ} {rev : A → A}
    (typ : Typical E l h) (ne : 0 < Fintype.card E) (sym : ∀ a, h a = h (rev a)) :
    ∀ a, l.w (rev a) = l.w a := by
  intro a
  apply mul_left_cancel₀ (show (Fintype.card E:ℝ) ≠ 0 by positivity)
  rw [← typ,← typ,sym a]

end Response.Regular
