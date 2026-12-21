module

public import CriticalQueryActualStencilTwoIsolatedTriples
public import CriticalQueryOldSquareStencilLedger
public import CriticalQueryActualStencilAllPatterns
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V I P : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq P]

def tripleSetPayoff (G : SimpleGraph V) [DecidableRel G.Adj] (label : I→V) (X : Finset I) : ℝ :=
  if (X.image label).card=3 then
    (((univ : Finset V).filter (fun w=>∀ i∈X,G.Adj (label i) w)).card:ℝ) else 0

theorem three_set_has_pair_remainder (X : Finset I) (hX : X.card=3) (a : I) (ha : a∈X) :
    ∃ x∈X,∃ y∈X,x≠a ∧ y≠a ∧ x≠y ∧ X={x,y,a} := by
  classical
  have hC : (X.erase a).card=2 := by rw [card_erase_of_mem ha,hX]
  obtain ⟨x,y,hN,hEq⟩ := card_eq_two.mp hC
  have hx : x∈X.erase a := by simp [hEq]
  have hy : y∈X.erase a := by simp [hEq]
  refine ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,(mem_erase.mp hx).1,
    (mem_erase.mp hy).1,hN,?_⟩
  rw [←insert_erase ha,hEq]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem triple_set_payoff_in_order (G : SimpleGraph V) [DecidableRel G.Adj] (label : I→V)
    (x y a : I) :
    tripleSetPayoff G label {x,y,a}=distinctTriplePayoff G (label x) (label y) (label a) := by
  classical
  have hX : (({x,y,a}:Finset I).image label)=({label x,label y,label a}:Finset V) := by simp
  have hN : ({label x,label y,label a}:Finset V).card=3↔
      label x≠label y ∧ label x≠label a ∧ label y≠label a := by
    by_cases hp : label x=label y
    · simp [hp,card_insert_le]
      have h := card_insert_le (label y) ({label a}:Finset V)
      rw [card_singleton] at h
      omega
    · by_cases hq : label x=label a
      · have h : ({label x,label y,label a}:Finset V)={label y,label a} := by
          rw [hq]
          ext w
          simp only [mem_insert,mem_singleton]
          tauto
        rw [h]
        have hh := card_insert_le (label y) ({label a}:Finset V)
        rw [card_singleton] at hh
        simp only [hq,ne_eq,not_true_eq_false,false_and,and_false,iff_false]
        omega
      · by_cases hr : label y=label a
        · have hh := card_insert_le (label x) ({label a}:Finset V)
          rw [card_singleton] at hh
          rw [hr] at hp ⊢
          simp only [insert_eq_of_mem (mem_singleton_self _),ne_eq,not_true_eq_false,and_false,iff_false]
          omega
        · rw [card_insert_of_not_mem (by simp [hp,hq]),card_insert_of_not_mem (by simpa using hr),
            card_singleton]
          simp [hp,hq,hr]
  have hF : ((univ : Finset V).filter (fun w=>∀ i∈({x,y,a}:Finset I),G.Adj (label i) w))=
      neighbors G (label x)∩neighbors G (label y)∩neighbors G (label a) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,neighbors,hostHits,mem_inter]
    constructor
    · intro H
      exact ⟨⟨H _ (by simp),H _ (by simp)⟩,H _ (by simp)⟩
    · rintro ⟨⟨hx,hy⟩,ha⟩ i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
  simp only [tripleSetPayoff,hX,hN,hF,distinctTriplePayoff,tripleCodegree]

omit [DecidableEq I] in
theorem isolated_role_has_other_color (c : I→P) (S : Finset I) (a x : I) (ha : a∈S) (hx : x∈S)
    (hn : a≠x) (hIso : a∉repeatedRole S c) : c x≠c a := by
  classical
  intro h
  have hSub : ({x,a}:Finset I)⊆S.filter (fun y=>c y=c a) := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact mem_filter.mpr ⟨hx,h⟩
    · exact mem_filter.mpr ⟨ha,rfl⟩
  have hCard := card_le_card hSub
  rw [card_pair hn.symm] at hCard
  exact hIso (mem_filter.mpr ⟨ha,hCard⟩)

#print axioms triple_set_payoff_in_order
#print axioms isolated_role_has_other_color
end
end JSP960.CriticalQuery.FixedSample
