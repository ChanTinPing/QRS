module

public import ZigzagTransUse
@[expose] public section

/-! The independent-mark lower bound. The hypothesis on completions
concerns only the unweighted assignment law under isolated fixed pairs. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}
variable {A B : Finset (Claim n)} {R : ℕ}


def markOdds (x : ℕ) := 1/(x:ℝ)^2

def markLoss (x L R : ℕ) (D : ℝ) :=
  L*markOdds x/((R:ℝ)+1)+L*D*(markOdds x)^2

def completionGood (V : Block n) (P : Finset (Block n)) (H : ER.Edges n)
    (M R : ℕ) (ε : ℝ) :=
  ∀ (S : Block n), S ⊆ V → S.card ≤ 2*R →
    ∀ τ : Equiv.Perm V, (∀ D ∈ P, (S ∩ D.image (move τ.symm)).card ≤ 2) →
    (1-ε)*((V.card-S.card).factorial:ℝ) ≤
      ((univ.filter fun σ => fixedSlots V S τ σ ∧ admissible H (rename σ.symm P) M).card:ℝ)

theorem factorial_pay {r x : ℕ} (hx : 0 < x) (h : 2*r ≤ x) :
    (x.factorial:ℝ)*(markOdds x)^r ≤ (x-2*r).factorial := by
  rw [markOdds,div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),← pow_mul]
  have he := Nat.factorial_mul_descFactorial h
  exact_mod_cast (he.ge.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)))

theorem plan_pay (hp : P ∈ parts V b k) (hv : H ⊆ inside V)
    (hn : 0 < V.card) {M : ℕ} {ε : ℝ} (he : ε ≤ 1)
    (hc : completionGood V P H M R ε) (a : A ∈ plans H P R) :
    (1-ε)*V.card.factorial*(markOdds V.card)^A.card ≤
      (((good V P H M).filter fun σ => meets σ A).card:ℝ) := by
  obtain ⟨τ,hτ⟩ := realize a hv hp
  have sv := occupied_sub a hv
  have hs := occupied_size a hv
  have card := card_le_card sv
  have hr : A.card ≤ R := (mem_filter.mp a).2.1
  have h := hc _ sv (by omega) τ (two_slots a hp hτ)
  rw [hs] at h
  have e : (univ.filter fun σ => fixedSlots V (occupied A) τ σ ∧ admissible H (rename σ.symm P) M) ⊆
      ((good V P H M).filter fun σ => meets σ A) := by
    intro σ hσ
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hσ).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,meets_fixed hτ h₁⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (factorial_pay hn (by omega)) (sub_nonneg.mpr he)).trans
    (h.trans (Nat.cast_le.mpr (card_le_card e)))

theorem independent_marks (hp : P ∈ parts V b k) (hv : H ⊆ inside V)
    (hn : 0 < V.card) {M : ℕ} {ε d : ℝ} (he : ε ≤ 1)
    (hd : Degree H d) (hc : completionGood V P H M R ε) :
    let L := H.card*(2*(internal P).card)
    let D := degreeBound b P H d
    (1-ε)*V.card.factorial*((1+markOdds V.card)^L*(1-markLoss V.card L R D)) ≤
      weightSum V P H M := by
  intro L D
  have hdg := incomp_bound hp hd hv
  have sub (i) (_ : i ∈ catalogue H P) : incompatible H P i ⊆ catalogue H P := filter_subset _ _
  have ir (i) (_ : i ∈ catalogue H P) : i ∉ incompatible H P i := fun h =>
    (mem_filter.mp h).2.1 rfl
  have h := bernoulli_lower (show 0 ≤ markOdds V.card by unfold markOdds; positivity)
    (incompatible H P) R sub ir hdg
  rw [catalogue_size hp] at h
  have hn' : 0 ≤ (1-ε)*(V.card.factorial:ℝ) :=
    mul_nonneg (sub_nonneg.mpr he) (by positivity)
  refine (mul_le_mul_of_nonneg_left h hn').trans (le_trans ?_ (double_count hp hv R M))
  rw [mul_sum]
  exact sum_le_sum fun _ a => plan_pay hp hv hn he hc a
#print axioms independent_marks

end Response.Zigzag.Replica.FibreRepair.Transition
end
