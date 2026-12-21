module

public import Response.ER.ExtensionPairs
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

theorem classify_sum {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (T : Finset Y) (f : X → Y) (w : X → ℝ) {B : ℝ}
    (nonneg : 0 ≤ B) (mem : ∀ x ∈ s, f x ∈ T)
    (localBound : ∀ x ∈ s, (∑ y ∈ s with f y = f x, w y) ≤ B) :
    (∑ x ∈ s, w x) ≤ T.card * B := by
  have split : (∑ x ∈ s, w x) = ∑ t ∈ T, ∑ x ∈ s with f x = t, w x := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => by simp [mem x hx]
  rw [split,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  by_cases e : ∃ x ∈ s, f x = t
  · obtain ⟨x,hx,rfl⟩ := e
    exact localBound x hx
  · push Not at e
    rw [filter_eq_empty_iff.mpr e,sum_empty]
    exact nonneg

theorem histogram_sum {X : Type*} {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    (s : Finset X) (f : X → I → A) (w : X → ℝ) {B : ℝ}
    (nonneg : 0 ≤ B)
    (localBound : ∀ x ∈ s,
      (∑ y ∈ s with histogram (f y) = histogram (f x), w y) ≤ B) :
    (∑ x ∈ s, w x) ≤ ((Fintype.card I:ℝ)+1)^Fintype.card A * B := by
  have h (x : X) (_ : x ∈ s) : histogram (f x) ∈ Profile.box I A := by
    apply (mem_box _).mpr
    intro a
    exact (single_le_sum (f := histogram (f x)) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq
      (Profile.total (f x))
  have z := classify_sum s (Profile.box I A) (fun x => histogram (f x)) w nonneg h localBound
  simpa only [Profile.box_sum,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using z

end Response.Regular
