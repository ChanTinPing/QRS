module

public import FVDLRSpec
public import FVDLRBalance
@[expose] public section

/-!
# Comparing single-step flows

Changing one bit alters exactly the incident internal bonds and its
exterior term. Thus the two conditional probabilities weighted by the
respective departure rates agree, without an estimate on the field.
-/

namespace FVGibbs
open MeasureTheory Filter Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {Λ : Finset ℤ}

def changeBit (a : Λ) (u : Pattern Λ) : Pattern Λ := Function.update u a (!(u a))

theorem change_twice (a : Λ) (u : Pattern Λ) : changeBit a (changeBit a u) = u := by
  ext j
  by_cases h : j = a
  · subst j; simp [changeBit]
  · simp [changeBit, h]

theorem restrict_toggle (a : Λ) (s : Config) :
    restrictSpin Λ (toggle a s) = changeBit a (restrictSpin Λ s) := by
  ext j
  by_cases h : j = a
  · subst j; simp [restrictSpin, toggle, changeBit]
  · simp [restrictSpin, toggle, changeBit, h, show j.val ≠ a.val from
      fun he => h (Subtype.ext he)]

theorem Outside.toggle_eq {X : Type} {g : Config → X} (hg : Outside Λ g)
    (a : Λ) (s : Config) : g (toggle a s) = g s := by
  apply hg
  intro j hj
  have hn : j ≠ a.val := fun he => hj (he.symm ▸ a.property)
  simp [toggle,hn]

private theorem bit_self (a : Λ) (u : Pattern Λ) :
    valSpin (changeBit a u) a = -valSpin u a := by
  unfold valSpin changeBit
  cases u a <;> simp

private theorem bit_other (a j : Λ) (h : j ≠ a) (u : Pattern Λ) :
    valSpin (changeBit a u) j = valSpin u j := by simp [valSpin, changeBit, h]

variable (β σ : ℝ) (ω : Ω)

private theorem pair_row (u : Pattern Λ) (a j : Λ) :
    pairTerm β σ ω Λ u a j + pairTerm β σ ω Λ u j a =
    valSpin u a * (interaction β σ ω a j * valSpin u j) := by
  rcases lt_trichotomy a j with h|h|h
  · have hn : a.val ≠ j.val := fun he => h.ne (Subtype.ext he)
    simp only [pairTerm, h, not_lt.mpr h.le, ite_false, ite_true, interaction, hn]
    ring
  · subst j; simp [pairTerm, interaction]
  · have hn : j.val ≠ a.val := fun he => h.ne (Subtype.ext he)
    rw [interaction_symm]
    simp only [pairTerm, h, not_lt.mpr h.le, ite_false, ite_true, interaction, hn]
    ring

private theorem pair_delta (a : Λ) (u : Pattern Λ) (i j : Λ) :
    pairTerm β σ ω Λ (changeBit a u) i j = pairTerm β σ ω Λ u i j +
      (if i = a then -2 * pairTerm β σ ω Λ u a j else 0) +
      (if j = a then -2 * pairTerm β σ ω Λ u i a else 0) := by
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j; simp [pairTerm]
    · simp only [pairTerm, bit_self, bit_other a j hj, hj, ite_true, ite_false]
      split <;> ring
  by_cases hj : j = a
  · subst j
    simp only [pairTerm, bit_self, bit_other a i hi, hi, ite_true, ite_false]
    split <;> ring
  · simp [pairTerm, bit_other a i hi, bit_other a j hj, hi, hj]

private theorem pair_sum (a : Λ) (u : Pattern Λ) :
    (∑ i, ∑ j, pairTerm β σ ω Λ (changeBit a u) i j) =
    (∑ i, ∑ j, pairTerm β σ ω Λ u i j) -
      2 * valSpin u a * ∑ j : Λ, interaction β σ ω a j * valSpin u j := by
  simp only [pair_delta, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = a then -2 * pairTerm β σ ω Λ u a j else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => pair_row β σ ω u a j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [mul_assoc 2, ← h]
  ring

theorem score_change (a : Λ) (s : Config)
    (h : Tendsto (fun r => trunc β σ ω a r s) atTop (𝓝 (localField β σ ω a s))) :
    score β σ ω Λ s (changeBit a (restrictSpin Λ s)) =
      score β σ ω Λ s (restrictSpin Λ s) - 2 * spin s a * localField β σ ω a s := by
  let u := restrictSpin Λ s
  have he (i : Λ) : valSpin (changeBit a u) i * exterior β σ ω Λ i s =
      valSpin u i * exterior β σ ω Λ i s +
        (if i = a then -2 * valSpin u a * exterior β σ ω Λ a s else 0) := by
    by_cases hi : i = a
    · subst i; rw [bit_self, ite_eq_left rfl]; ring
    · rw [bit_other a i hi, ite_eq_right hi, add_zero]
  unfold score
  rw [pair_sum, (exterior_limit β σ ω Λ a s h).2]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    show ∀ i : Λ, valSpin (restrictSpin Λ s) i = spin s i from fun i => rfl, u]
  ring

private theorem field_toggle (i : ℤ) (s : Config) :
    localField β σ ω i (toggle i s) = localField β σ ω i s := by
  have h (j : ℤ) (hj : j ≠ i) : spin (toggle i s) j = spin s j := by
    simp [spin, toggle, hj]
  have he (r : ℕ) : trunc β σ ω i r (toggle i s) = trunc β σ ω i r s := by
    unfold trunc
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h _ (by omega), h _ (by omega)]
  simp only [localField, he]

theorem gamma_rate (a : Λ) (s : Config)
    (h : Tendsto (fun r => trunc β σ ω a r s) atTop (𝓝 (localField β σ ω a s))) :
    gamma β σ ω Λ s (restrictSpin Λ (toggle a s)) * c β σ ω a (toggle a s) =
    gamma β σ ω Λ s (restrictSpin Λ s) * c β σ ω a s := by
  have hs : spin (toggle a s) a = -spin s a := by
    unfold spin toggle
    cases s a <;> simp
  unfold gamma c
  rw [restrict_toggle, score_change _ _ _ _ _ h, field_toggle, hs, mul_neg 2, neg_mul, exp_neg,
    exp_sub]
  have hn : 0 < ∑ v : Pattern Λ, exp (score β σ ω Λ s v) :=
    Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have he := exp_pos (2 * spin s a * localField β σ ω a s)
  field_simp
  ring

end
end FVGibbs
