module

public import ERWarningChild
public import ERWarningMarginals
@[expose] public section

/-! A selected continuation tilts the distribution of the parent
history. The price is summed over all positions of that child, so the
history builder need not be invariant under permutations. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} {J : Type} [Fintype J] (hk : 2 ≤ k)
  (ν : Probe.Law J) (U : J → ER.Law)

def weight (k : ℕ) (B : (Fin (n+1) → J) → J) (z q : J) :=
  ∑ c, raw ν U (child k B c q z)

include hk in
theorem weight_nonneg (B : (Fin (n+1) → J) → J) (z q : J) :
    0 ≤ weight ν U k B z q :=
  sum_nonneg fun c _ => raw_nonneg ν U (child_nonneg hk B c q z)

include hk in
theorem weight_sum {P : ER.Law} (mix : Mixture ν U P)
    (B : (Fin (n+1) → J) → J) (z : J) :
    (∑ q, weight ν U k B z q) =
      μ ν U z * (((n:ℝ)+1) * Macro.outsideCost k P n) := by
  unfold weight
  rw [sum_comm]
  simp only [child_sum hk ν U mix,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,μ]
  ring

def normalize (f : J → ℝ) (nn : ∀ i, 0 ≤ f i) : Probe.Law J :=
  if h : (∑ i, f i) = 0 then ν else
    ⟨fun i => f i / ∑ j, f j,fun i => div_nonneg (nn i) (sum_nonneg fun j _ => nn j),
      by rw [← sum_div,div_self h]⟩

theorem normalize_eq (f : J → ℝ) (nn : ∀ i, 0 ≤ f i) (q : J) :
    f q = (∑ i, f i) * (normalize ν f nn).w q := by
  unfold normalize
  split
  next h =>
    rw [h,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp h q (mem_univ _)
  next h => exact (mul_div_cancel₀ _ h).symm

def tilt : ∀ {n : ℕ}, ((Fin n → J) → J) → J → Probe.Law J
  | 0, _, _ => ν
  | _+1, B, z => normalize ν (weight ν U k B z) (weight_nonneg hk ν U B z)

theorem weight_eq {P : ER.Law} (mix : Mixture ν U P) (B : (Fin (n+1) → J) → J) (z q : J) :
    weight ν U k B z q = μ ν U z *
      (((n:ℝ)+1) * Macro.outsideCost k P n) * (tilt hk ν U B z).w q := by
  rw [← weight_sum hk ν U mix]
  exact normalize_eq ν _ (weight_nonneg hk ν U B z) q

#print axioms weight_eq
end Response.ERLower.WordKernel
