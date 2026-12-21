module

public import ZigzagRepairNextClose
@[expose] public section

/-! Outside exact matches, medium or large cells are covered by a
bounded set of rows or columns. This replaces a count of cells by
a bound on their entire union, in either direction. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
variable {P Q : Finset (Block n)} {L : Block n → Prop} {X : Graph n}
  {g m : ℕ} {D : ℝ}

def Separated (P Q : Finset (Block n)) (m : ℕ) (D : ℝ) :=
  ∃ R S : Finset (Block n), R ⊆ P ∧ S ⊆ Q ∧ (R.card:ℝ) ≤ D^5 ∧ (S.card:ℝ) ≤ D^5 ∧
    ∀ A ∈ P, ∀ U ∈ Q, m ≤ (U ∩ A).card → A = U ∨ A ∈ R ∨ U ∈ S

theorem Separated.symm (h : Separated P Q m D) : Separated Q P m D := by
  obtain ⟨R,S,r,s,hr,hs,test⟩ := h
  refine ⟨S,R,s,r,hs,hr,?_⟩
  intro A ha U hu e
  rcases test U hu A ha (by rwa [inter_comm]) with eq|r|s
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr r)
  exact Or.inr (Or.inl s)

theorem Screen.separated (h : Screen L P b g m D X) (h' : Screen L Q b g m D X)
    (s : Shape P b g) (s' : Shape Q b g) (hm : 2 ≤ m)
    (lp : ∀ A ∈ P, L A) (lq : ∀ U ∈ Q, L U)
    (p : Disjoint X.val (internal P)) (q : Disjoint X.val (internal Q)) :
    Separated P Q m D := by
  refine ⟨marked L P X,marked L Q X,filter_subset _ _,filter_subset _ _,h.marked_bound,
    h'.marked_bound,?_⟩
  intro A ha U hu e
  have pa : Disjoint X.val (inside A) := p.mono_right fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩
  have qu : Disjoint X.val (inside U) := q.mono_right fun _ hx => mem_biUnion.mpr ⟨U,hu,hx⟩
  have u := h.close s hm (lq U hu) qu (s'.gap U hu) (s'.cap U hu) ha e
  have a := h'.close s' hm (lp A ha) pa (s.gap A ha) (s.cap A ha) hu (by rwa [inter_comm])
  by_cases eu : (U \ A).card = 1
  · exact Or.inr (Or.inl (marked_of_extra (lq U hu) qu ha eu a))
  by_cases ea : (A \ U).card = 1
  · exact Or.inr (Or.inr (marked_of_extra (lp A ha) pa hu ea u))
  exact Or.inl (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))))

def shared (P Q : Finset (Block n)) := (P ∩ Q).biUnion id

theorem union_bound {R : Finset (Block n)} (s : Shape P b g) (sub : R ⊆ P)
    (bound : (R.card:ℝ) ≤ D^5) :
    ((R.biUnion id).card:ℝ) ≤ D^5 * b := by
  have e : (R.biUnion id).card ≤ R.card*b := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => b)
      fun A ha => s.cap A (sub ha)).trans_eq ?_)
    rw [sum_const,smul_eq_mul]
  exact le_trans (by exact_mod_cast e : ((R.biUnion id).card:ℝ) ≤ R.card*(b:ℝ))
    (mul_le_mul_of_nonneg_right bound (by positivity))

theorem Separated.cover (h : Separated P Q m D) (s : Shape P b g) (s' : Shape Q b g) :
    ∃ Z : Block n, (Z.card:ℝ) ≤ 2*D^5*b ∧
      ∀ A ∈ P, ∀ U ∈ Q, m ≤ (U ∩ A).card → A = U ∨ U ∩ A ⊆ Z := by
  obtain ⟨R,S,r,q,hr,hs,test⟩ := h
  refine ⟨R.biUnion id ∪ S.biUnion id,?_,?_⟩
  · have le := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (R.biUnion id) (S.biUnion id))
    rw [Nat.cast_add] at le
    linarith only [le,union_bound s r hr,union_bound s' q hs]
  intro A ha U hu e
  rcases test A ha U hu e with eq|r|q
  · exact Or.inl eq
  · exact Or.inr fun x hx => mem_union_left _ (mem_biUnion.mpr ⟨A,r,(mem_inter.mp hx).2⟩)
  exact Or.inr fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨U,q,(mem_inter.mp hx).1⟩)

#print axioms Screen.separated
#print axioms Separated.cover
end Witness

end Response.Zigzag.Replica.FibreRepair
