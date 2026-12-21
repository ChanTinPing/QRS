module

public import Response.Regular.PinTail
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C D : Type*} [DecidableEq C] [Fintype D] [DecidableEq D]

def voidBit (x : ℝ) (s : Bool) := if s then 1 - exp (-x) else exp (-x)

def voidLaw (d : ℝ) (p : D → ℝ) (w : D → Bool) := ∏ a, voidBit (d*p a) (w a)

omit [DecidableEq D] in
theorem voidLaw_nonneg {d : ℝ} {p : D → ℝ} (hd : 0 ≤ d) (hp : ∀ a, 0 ≤ p a)
    (w : D → Bool) : 0 ≤ voidLaw d p w := by
  apply Finset.prod_nonneg
  intro a _
  unfold voidBit
  split
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd (hp _))))
  · exact (exp_pos _).le

/-- An exponential of a sum of intensities is an exact finite void probability. -/
theorem void_exact (d : ℝ) (p : D → ℝ) (H : D → Prop) [DecidablePred H] :
    (∑ w : D → Bool, if ∀ a, H a → w a = false then voidLaw d p w else 0) =
      exp (-d * ∑ a, if H a then p a else 0) := by
  let f := fun (a : D) (s : Bool) => if H a ∧ s = true then (0:ℝ) else voidBit (d*p a) s
  have eq (a : D) : exp (-d * (if H a then p a else 0)) = ∑ s, f a s := by
    by_cases hx : H a <;> simp [f,voidBit,hx,neg_mul]
  rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [eq]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  split
  next h =>
    exact Finset.prod_congr rfl fun a _ => (ite_eq_right
      (show ¬(H a ∧ w a = true) from fun ⟨ha,hw⟩ => by simp [h a ha] at hw)).symm
  next h =>
    push Not at h
    obtain ⟨a,ha,hb⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [f,ha,hb])

def bitMissing (S : Finset C) (π : D → C) (w : D → Bool) :=
  S.filter fun c => ∀ a, π a = c → w a = false

omit [DecidableEq D] in
theorem bitMissing_iff (π : D → C) {S I : Finset C} (hi : I ⊆ S) (w : D → Bool) :
    I ⊆ bitMissing S π w ↔ ∀ a, π a ∈ I → w a = false := by
  constructor
  · exact fun h a ha => (Finset.mem_filter.mp (h ha)).2 a rfl
  · exact fun h i hI => Finset.mem_filter.mpr ⟨hi hI,fun a e => h a (e.symm ▸ hI)⟩

end Response.Regular
