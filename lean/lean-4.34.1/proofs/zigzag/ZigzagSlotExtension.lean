module

public import ZigzagCellOccupancyBound
public import Response.Zigzag.Fall
@[expose] public section

/-! A partial slot assignment leaves the exact falling factorial
bound on new specified points. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def fixedSlots (V S : Finset X) (τ : Equiv.Perm V) (σ : Equiv.Perm V) : Prop :=
  ∀ v ∈ S, Slots.move σ v = Slots.move τ v

def availableSlots (V S H : Finset X) (τ : Equiv.Perm V) : Finset X :=
  H \ S.image (Slots.move τ)

theorem fixedSlots_extension_count (V S T H : Finset X) (τ : Equiv.Perm V)
    (sv : S ⊆ V) (tv : T ⊆ V) (st : Disjoint S T) :
    ((univ : Finset (Equiv.Perm V)).filter (fun σ =>
      fixedSlots V S τ σ ∧ ∀ v ∈ T, Slots.move σ v ∈ H)).card ≤
      (availableSlots V S H τ).card.descFactorial T.card*(V.card-S.card-T.card).factorial := by
  let G := (univ : Finset (Equiv.Perm V)).filter (fun σ =>
    fixedSlots V S τ σ ∧ ∀ v ∈ T, Slots.move σ v ∈ H)
  let P : S ⊕ Unit → Finset X
    | Sum.inl v => {v.val}
    | Sum.inr _ => T
  let D : S ⊕ Unit → Finset X
    | Sum.inl v => {Slots.move τ v.val}
    | Sum.inr _ => availableSlots V S H τ
  have sub : G ⊆ univ.filter (Slots.fits (V:=V) P D) := by
    intro σ hs
    obtain ⟨fixed,allowed⟩ := (mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (p|_) v hp
    · have eq : v = p.val := mem_singleton.mp hp
      subst v
      exact mem_singleton.mpr (fixed p.val p.property)
    · refine mem_sdiff.mpr ⟨allowed v hp,?_⟩
      rintro him
      obtain ⟨a,ha,eq⟩ := mem_image.mp him
      have same : a = v := (Slots.move σ).injective ((fixed a ha).trans eq)
      exact disjoint_left.mp st ha (same.symm ▸ hp)
  have Hs (p : S ⊕ Unit) : P p ⊆ V := by
    cases p with
    | inl p => exact singleton_subset_iff.mpr (sv p.property)
    | inr _ => exact tv
  have U : (univ : Finset (S ⊕ Unit)).biUnion P = S ∪ T := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨p|p,hp⟩
      · exact Or.inl (mem_singleton.mp hp ▸ p.property)
      · exact Or.inr hp
    · rintro (hs|ht)
      · exact ⟨Sum.inl ⟨v,hs⟩,mem_singleton_self _⟩
      · exact ⟨Sum.inr (),ht⟩
  have num : (∏ p : S ⊕ Unit, (D p).card.descFactorial (P p).card) =
      (availableSlots V S H τ).card.descFactorial T.card := by
    rw [Fintype.prod_sum_type]
    simp [P,D]
  have cnt := Slots.assignment (V:=V) P D Hs
  rw [U,card_union_of_disjoint st,num,← Nat.sub_sub] at cnt
  exact (card_le_card sub).trans cnt

theorem slotFactorial_ratio {N H z : ℕ} (Npos : 0 < N) (Hle : H ≤ N) (zle : z ≤ N) :
    ((H.descFactorial z:ℕ):ℝ)*((N-z).factorial:ℝ)/(N.factorial:ℝ) ≤ ((H:ℝ)/N)^z := by
  have fac : ((N-z).factorial:ℝ)*(N.descFactorial z:ℝ) = N.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial zle
  have nx : (0:ℝ)<N := by positivity
  have dx : (0:ℝ)<N.descFactorial z := by exact_mod_cast Nat.descFactorial_pos.mpr zle
  have e : (H.descFactorial z:ℝ)*((N-z).factorial:ℝ)/((N-z).factorial*(N.descFactorial z:ℝ)) =
      (H.descFactorial z:ℝ)/(N.descFactorial z:ℝ) := by
    rw [mul_comm ((N-z).factorial:ℝ),mul_div_mul_right _ _ (by positivity)]
  rw [← fac,e,div_pow,div_le_div_iff₀ dx (by positivity),mul_comm]
  exact_mod_cast Response.Zigzag.fall N H z Hle

end Response.Zigzag.Replica.FibreRepair
