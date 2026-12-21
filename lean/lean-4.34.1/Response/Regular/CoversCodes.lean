module

public import Response.Regular.ChargedBlock
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
variable {R : PinRule ι A Γ}

def CoversCodes (V : PinView R) (F : Finset (Finset A)) :=
  ∀ u ∈ R.states, R.coeff u ≠ 0 →
    V.selected u ∈ F ∧ |R.coeff u| ≤ 2^(V.selected u).card

theorem covers_hard (S : Finset A) :
    CoversCodes (hardView (ι:=ι) S S) S.powerset := by
  intro u _ h
  change pinSign S S u ≠ 0 at h
  change selectCode u ∈ S.powerset ∧ |pinSign S S u| ≤ 2^(selectCode u).card
  constructor
  · apply Finset.mem_powerset.mpr
    intro c m
    have w := (Finset.mem_filter.mp m).2
    by_contra r
    apply h
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    cases e : u c with
    | none => exact (w e).elim
    | some i => cases i <;> simp [codeSign,r]
  · refine le_trans ?_ (one_le_pow₀ (by norm_num))
    unfold pinSign
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro c _
    cases u c with
    | none => simp [codeSign]
    | some i =>
      by_cases t : c ∈ S <;> cases i <;> simp [codeSign,t]

def pairSubsets (S : Finset A) := S.powerset.filter fun I => 2 ≤ I.card

omit [DecidableEq ι] [Fintype A] in
theorem covers_soft (S : Finset A) :
    CoversCodes (softView (ι:=ι) S) (pairSubsets S) := by
  intro I hi h
  change twoMissSign I ≠ 0 at h
  change I ∈ pairSubsets S ∧ |twoMissSign I| ≤ 2^I.card
  have u : 2 ≤ I.card := by
    by_contra! l
    rcases (show I.card = 0 ∨ I.card = 1 by omega) with e|e
    · exact h (by simp [Finset.card_eq_zero.mp e,twoMissSign])
    · have n : I ≠ ∅ := by intro b; simp [b] at e
      exact h (by simp [twoMissSign,e,n])
  refine ⟨Finset.mem_filter.mpr ⟨hi,u⟩,?_⟩
  have e : I ≠ ∅ := by intro m; simp [m] at u
  have m : (2:ℝ) ≤ I.card := by exact_mod_cast u
  simp only [twoMissSign,e,↓reduceIte,add_zero,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_nonneg (by linarith : 0 ≤ (I.card:ℝ)-1)]
  exact le_trans (sub_le_self _ (by norm_num)) (by exact_mod_cast (Nat.lt_two_pow_self (n:=I.card)).le)

end Response.Regular
