module

public import ZigzagSlotExtension
@[expose] public section

/-! Finite marked-slot counting with a fixed partial assignment.
The placement denominator is charged only on the newly specified
points, and only assignments realized in the retained set enter. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Slots
variable {X I J : Type} [DecidableEq X] [Fintype I] {V S : Finset X}

theorem fixed_assignment (τ : Equiv.Perm V) (D A : I → Finset X)
    (hs : S ⊆ V) (ha : ∀ i, A i ⊆ V) (hd : ∀ i, Disjoint S (A i)) :
    (univ.filter (fun σ => fixedSlots V S τ σ ∧ fits A D σ)).card ≤
    (∏ i, (D i).card.descFactorial (A i).card) *
      (V.card-S.card-(univ.biUnion A).card).factorial := by
  let T : S ⊕ I → Finset X
    | Sum.inl v => {v.val}
    | Sum.inr i => A i
  let R : S ⊕ I → Finset X
    | Sum.inl v => {move τ v.val}
    | Sum.inr i => D i
  have sub : (univ.filter (fun σ => fixedSlots V S τ σ ∧ fits A D σ)) ⊆
      univ.filter (fits (V := V) T R) := by
    intro σ h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (v|i) x hx
    · have e : x = v.val := mem_singleton.mp hx
      subst x
      exact mem_singleton.mpr (h₁ v.val v.property)
    exact h₂ i x hx
  have su (p : S ⊕ I) : T p ⊆ V := by
    cases p with
    | inl v => exact singleton_subset_iff.mpr (hs v.property)
    | inr i => exact ha i
  have eq : univ.biUnion T = S ∪ univ.biUnion A := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨v|i,h⟩
      · exact Or.inl (mem_singleton.mp h ▸ v.property)
      exact Or.inr ⟨i,h⟩
    rintro (h|⟨i,h⟩)
    · exact ⟨Sum.inl ⟨x,h⟩,mem_singleton_self _⟩
    exact ⟨Sum.inr i,h⟩
  have dis : Disjoint S (univ.biUnion A) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hd i) hx hi
  have f := assignment (V := V) T R su
  rw [eq,card_union_of_disjoint dis,← Nat.sub_sub,Fintype.prod_sum_type] at f
  simpa only [T,R,card_singleton,Nat.descFactorial_one,prod_const_one,one_mul] using (card_le_card sub).trans f

def slotWeight (D A : Finset X) (m : ℕ) := ((D.card.descFactorial A.card):ℝ)/(m:ℝ)^A.card

theorem fixed_weight (τ : Equiv.Perm V) (D A : I → Finset X) (Ω : Finset (Equiv.Perm V))
    (hs : S ⊆ V) (ha : ∀ i, A i ⊆ V) (hd : ∀ i, Disjoint S (A i))
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    {m : ℕ} (hm : 0 < m)
    (short : ∀ σ ∈ Ω, fits A D σ → m + ∑ i, (A i).card ≤ V.card-S.card) :
    ((Ω.filter (fits A D)).card:ℝ) ≤ (V.card-S.card).factorial * ∏ i, slotWeight (D i) (A i) m := by
  by_cases hv : (Ω.filter (fits A D)).Nonempty
  · obtain ⟨σ,hσ⟩ := hv
    obtain ⟨ho,fit⟩ := mem_filter.mp hσ
    have h := short σ ho fit
    have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint A := fun i _ j _ ne =>
      disjoint_left.mpr fun x hx hy => disjoint_left.mp (dis ne) (fit i x hx) (fit j x hy)
    let z := ∑ i, (A i).card
    let N := V.card-S.card
    have ez : (univ.biUnion A).card = z := card_biUnion pair
    have sub : Ω.filter (fits A D) ⊆ univ.filter (fun σ => fixedSlots V S τ σ ∧ fits A D σ) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,fix _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have cnt := (card_le_card sub).trans (fixed_assignment τ D A hs ha hd)
    rw [ez] at cnt
    have hz : m+z ≤ N := h
    have low : m^z ≤ N.descFactorial z :=
      (Nat.pow_le_pow_left (by omega : m ≤ N+1-z) z).trans (Nat.pow_sub_le_descFactorial _ _)
    have pay : (N-z).factorial*m^z ≤ N.factorial :=
      (Nat.mul_le_mul_left _ low).trans_eq (Nat.factorial_mul_descFactorial (by omega))
    unfold slotWeight
    rw [prod_div_distrib,prod_pow_eq_pow_sum,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (m^z) cnt).trans (by
      rw [mul_assoc,mul_comm N.factorial]
      exact Nat.mul_le_mul_left _ pay)
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by unfold slotWeight; positivity)
#print axioms fixed_weight

end Response.Zigzag.Replica.FibreRepair.Transition
end