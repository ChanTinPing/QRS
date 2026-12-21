module

public import ZigzagTransSlots
@[expose] public section

/-! Arbitrary finite catalogues of marks, one mark per slot class.
The catalogue can depend on the exposed part of the assignment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Slots
variable {X I J : Type} [DecidableEq X] [Fintype I] {V S : Finset X}

def markCount (D : Finset X) (L : Finset J) (A : J → Finset X) (σ : Equiv.Perm V) :=
  ((L.filter fun j => allow σ D (A j)).card:ℝ)

theorem mark_average (τ : Equiv.Perm V) (D : I → Finset X) (L : I → Finset J)
    (A : J → Finset X) (Ω : Finset (Equiv.Perm V))
    (hs : S ⊆ V) (ha : ∀ j, A j ⊆ V) (hd : ∀ j, Disjoint S (A j))
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    {m : ℕ} (hm : 0 < m)
    (short : ∀ σ ∈ Ω, ∀ f : I → J, (∀ i, f i ∈ L i) →
      fits (fun i => A (f i)) D σ → m + ∑ i, (A (f i)).card ≤ V.card-S.card) :
    (∑ σ ∈ Ω, ∏ i, markCount (D i) (L i) A σ) ≤
      (V.card-S.card).factorial * ∏ i, ∑ j ∈ L i, slotWeight (D i) (A j) m := by
  have e (D : Finset X) (L : Finset J) (σ : Equiv.Perm V) :
      markCount D L A σ = ∑ j ∈ L, if allow σ D (A j) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [e,prod_univ_sum]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro f hf
  have choice := Fintype.mem_piFinset.mp hf
  refine le_trans ?_ (fixed_weight τ D (fun i => A (f i)) Ω hs
    (fun _ => ha _) (fun _ => hd _) dis fix hm (fun σ h => short σ h f choice))
  rw [← mul_one (((Ω.filter (fits (fun i => A (f i)) D)).card):ℝ),← nsmul_eq_mul,← sum_const,
    sum_filter]
  apply sum_le_sum
  intro σ _
  split
  · rename_i h
    exact le_of_eq ((prod_congr rfl (fun i _ => ite_eq_left (show allow σ (D i) (A (f i))
      from h i))).trans prod_const_one)
  rename_i h
  have he : ∃ i, ¬allow σ (D i) (A (f i)) := by
    by_contra! hh
    exact h hh
  obtain ⟨i,hi⟩ := he
  exact le_of_eq (prod_eq_zero (mem_univ i) (ite_eq_right hi))
#print axioms mark_average

end Response.Zigzag.Replica.FibreRepair.Transition
end
