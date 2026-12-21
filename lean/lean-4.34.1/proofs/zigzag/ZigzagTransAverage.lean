module

public import ZigzagTransShortInterface
@[expose] public section

/-! A symmetric averaging step. The classification of the pair
may be different in each direction. -/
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

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


theorem average_sides {A B : Type} (S : Finset A) (T : Finset B)
    (p : A → ℝ) (q : B → ℝ) (pn : ∀ σ, 0 ≤ p σ) (qn : ∀ τ, 0 ≤ q τ)
    (F R : A → B → ℝ) (L : B → A → ℝ) (u : A → B → Prop) {v : ℝ}
    (both : ∀ σ ∈ S, ∀ τ ∈ T, 2*F σ τ ≤ R σ τ + L τ σ)
    (fwd : (∑ σ ∈ S, p σ * ∑ τ ∈ T, q τ * (if u σ τ then R σ τ else 0)) ≤ v)
    (rev : (∑ τ ∈ T, q τ * ∑ σ ∈ S, p σ * (if u σ τ then L τ σ else 0)) ≤ v) :
    (∑ σ ∈ S, p σ * ∑ τ ∈ T, q τ * (if u σ τ then F σ τ else 0)) ≤ v := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul v]
  refine le_trans ?_ (add_le_add fwd rev)
  simp only [mul_sum]
  rw [sum_comm (s:=T),← sum_add_distrib]
  apply sum_le_sum
  intro σ hs
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro τ ht
  by_cases h : u σ τ
  · simp only [ite_eq_left h]
    have e := mul_le_mul_of_nonneg_left (both σ hs τ ht) (mul_nonneg (pn σ) (qn τ))
    linarith only [e]
  simp only [ite_eq_right h,mul_zero,add_zero,le_refl]

#print axioms average_sides

end Response.Zigzag.Replica.FibreRepair.Transition
end
