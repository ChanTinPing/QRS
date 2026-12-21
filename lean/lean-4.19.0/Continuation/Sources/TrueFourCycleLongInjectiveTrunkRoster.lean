module

public import TrueFourCycleLongInjectiveTrunkRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveTrunkSteps (T : Finset Offer) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) : Finset (Offer×Edge) :=
  (longInjectiveTrunkOffers T e p Old).biUnion
    (fun t=>(degreeGateFirstChildren e t).map ⟨Prod.mk t,fun _ _ h=>congrArg Prod.snd h⟩)

theorem longInjective_trunk_step_mem (T : Finset Offer) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) (a : Offer×Edge) :
    a∈longInjectiveTrunkSteps T e p Old ↔ a.1∈longInjectiveTrunkOffers T e p Old ∧
      a.2∈degreeGateFirstChildren e a.1 := by
  rcases a with ⟨t,v⟩
  constructor
  · intro h
    obtain ⟨s,hs,hb0⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,he⟩ := mem_map.mp hb0
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hs,hb⟩
  · intro h
    exact mem_biUnion.mpr ⟨t,h.1,mem_map.mpr ⟨v,h.2,rfl⟩⟩

theorem longInjective_trunk_step_count (T : Finset Offer) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) (hS : e.1<e.2) :
    (longInjectiveTrunkSteps T e p Old).card=2*(longInjectiveTrunkOffers T e p Old).card := by
  unfold longInjectiveTrunkSteps
  rw [card_biUnion]
  · simp only [card_map]
    calc
      _ = ∑ t∈longInjectiveTrunkOffers T e p Old,2 := by
        apply sum_congr rfl
        intro t ht
        exact longInjective_two_actual_children e t hS (mem_filter.mp (mem_filter.mp ht).1).2.2
      _ = _ := by simp [mul_comm]
  · intro t ht s hs hNe
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,_,hE⟩ := mem_map.mp ha
    obtain ⟨w,_,hF⟩ := mem_map.mp hb
    exact hNe (congrArg Prod.fst (hE.trans hF.symm))

def longInjectiveLastBirthRoster (T : Finset Offer) :
    ℕ→Edge→Option Offer→Finset ℕ→Finset (DegreeGateWord×Offer)
  | 0,e,p,Old =>
    (longInjectiveTrunkOffers T e p Old).map ⟨fun t=>([],t),fun _ _ h=>congrArg Prod.snd h⟩
  | k+1,e,p,Old =>
    (longInjectiveTrunkSteps T e p Old).biUnion fun t =>
      (longInjectiveLastBirthRoster T k t.2 (some t.1) (insert (degreeGateThird e t.1) Old)).map
        ⟨(fun A=>(t::A.1,A.2)),fun _ _ h=>Prod.ext (List.cons.inj (Prod.mk.inj h).1).2
          (Prod.mk.inj h).2⟩

/-- The count has precisely k ordinary two-directed-child rows, then
one live common birth with no child choice already charged. -/
theorem longInjective_trunk_extension_count (T : Finset Offer) (k : ℕ) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) :
    (longInjectiveLastBirthRoster T (k+1) e p Old).card =
      ∑ t∈longInjectiveTrunkSteps T e p Old,
        (longInjectiveLastBirthRoster T k t.2 (some t.1) (insert (degreeGateThird e t.1) Old)).card := by
  rw [longInjectiveLastBirthRoster]
  rw [card_biUnion]
  · simp
  · intro t ht s hs hNe
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,_,hE⟩ := mem_map.mp ha
    obtain ⟨w,_,hF⟩ := mem_map.mp hb
    exact hNe (List.cons.inj (congrArg Prod.fst (hE.trans hF.symm))).1

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
