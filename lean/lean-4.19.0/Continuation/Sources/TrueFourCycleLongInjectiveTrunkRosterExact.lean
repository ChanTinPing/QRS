module

public import TrueFourCycleLongInjectiveTrunkCount
public import TrueFourCycleLongInjectiveTrunkSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def longInjectiveRawLastBirths (e : Edge) (W : DegreeGateWord) (t : Offer) :=
  longInjectiveRawBirths e W++[degreeGateThird (degreeGateWordEnd e W) t]

theorem longInjective_raw_end_cons (e : Edge) (a : Offer×Edge) (W : DegreeGateWord) :
    degreeGateWordEnd e (a::W)=degreeGateWordEnd a.2 W := by
  cases W with
  | nil => rfl
  | cons y ys => simp [degreeGateWordEnd,List.getLast?_cons_cons,List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y ys)]

theorem longInjective_raw_last_cons (p : Option Offer) (a : Offer×Edge) (W : DegreeGateWord) :
    degreeGateWordLast p (a::W)=degreeGateWordLast (some a.1) W := by
  cases W with
  | nil => rfl
  | cons y ys => simp [degreeGateWordLast,List.getLast?_cons_cons,List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y ys)]

theorem longInjective_raw_births_cons (e : Edge) (a : Offer×Edge) (W : DegreeGateWord) :
    longInjectiveRawBirths e (a::W)=degreeGateThird e a.1::longInjectiveRawBirths a.2 W := by
  obtain ⟨t,f⟩ := a
  rfl

theorem longInjective_raw_last_births_cons (e : Edge) (a : Offer×Edge) (W : DegreeGateWord) (t : Offer) :
    longInjectiveRawLastBirths e (a::W) t=degreeGateThird e a.1::longInjectiveRawLastBirths a.2 W t := by
  rw [longInjectiveRawLastBirths,longInjectiveRawLastBirths,
    longInjective_raw_births_cons,longInjective_raw_end_cons,List.cons_append]

theorem longInjective_fresh_cons_iff (Old : Finset ℕ) (v : ℕ) (L : List ℕ) :
    ((v::L).Nodup ∧ ∀ x∈v::L,x∉Old) ↔
    v∉Old ∧ L.Nodup ∧ ∀ x∈L,x∉insert v Old := by
  simp only [List.nodup_cons,List.mem_cons,Finset.mem_insert]
  constructor
  · rintro ⟨⟨hV,hN⟩,hOld⟩
    refine ⟨hOld v (Or.inl rfl),hN,?_⟩
    rintro x hx (h|h)
    · exact hV (h ▸ hx)
    · exact hOld x (Or.inr hx) h
  · rintro ⟨hV,hN,hOld⟩
    refine ⟨⟨fun h=>hOld v h (Or.inl rfl),hN⟩,?_⟩
    rintro x (rfl|hx)
    · exact hV
    · exact fun H=>hOld x hx (Or.inr H)

/-- The forward enumeration is an exact physical roster. Middle
trunk offers retain the actual parent; the last offer is chosen only
once, before its two ordered fork-child choices. -/
theorem longInjective_last_birth_roster_iff (T : Finset Offer)
    (k : ℕ) (e : Edge) (p : Option Offer) (Old : Finset ℕ) (W : DegreeGateWord) (t : Offer) :
    (W,t)∈longInjectiveLastBirthRoster T k e p Old ↔
      W.length=k ∧ degreeGateAllowedWord T e p W ∧
        t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W) ∧
        (longInjectiveRawLastBirths e W t).Nodup ∧
        ∀ v∈longInjectiveRawLastBirths e W t,v∉Old := by
  induction k generalizing e p Old W with
  | zero =>
    cases W with
    | nil =>
      rw [longInjectiveLastBirthRoster,mem_map]
      change (∃ a ∈ longInjectiveTrunkOffers T e p Old, (([] : DegreeGateWord),a) = ([],t)) ↔ _
      simp [longInjectiveRawLastBirths,longInjectiveRawBirths,degreeGatePhysicalWordLabels,
        longInjectiveTrunkOffers,degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast,
        mem_filter]
    | cons a W =>
      apply iff_of_false _ (by simp)
      intro h
      rw [longInjectiveLastBirthRoster] at h
      obtain ⟨u,_,hu⟩ := mem_map.mp h
      change (([] : DegreeGateWord),u) = (a::W,t) at hu
      cases (Prod.mk.inj hu).1
  | succ k ih =>
    cases W with
    | nil =>
      apply iff_of_false _ (by simp)
      intro h
      rw [longInjectiveLastBirthRoster] at h
      obtain ⟨a,_,hA⟩ := mem_biUnion.mp h
      obtain ⟨⟨W,u⟩,_,hu⟩ := mem_map.mp hA
      change (a::W,u) = ([],t) at hu
      cases (Prod.mk.inj hu).1
    | cons a W =>
      have hM : (a::W,t)∈longInjectiveLastBirthRoster T (k+1) e p Old ↔
          a∈longInjectiveTrunkSteps T e p Old ∧
          (W,t)∈longInjectiveLastBirthRoster T k a.2 (some a.1) (insert (degreeGateThird e a.1) Old) := by
        constructor
        · intro H
          obtain ⟨b,hb,hM⟩ := mem_biUnion.mp H
          obtain ⟨⟨B,q⟩,hB,hEq⟩ := mem_map.mp hM
          obtain ⟨hW,hQ⟩ := Prod.mk.inj hEq
          obtain ⟨rfl,rfl⟩ := List.cons.inj hW
          change q=t at hQ
          subst q
          exact ⟨hb,hB⟩
        · rintro ⟨ha,hB⟩
          exact mem_biUnion.mpr ⟨a,ha,mem_map.mpr ⟨(W,t),hB,rfl⟩⟩
      rw [hM,longInjective_trunk_step_mem,ih,longInjective_raw_end_cons,
        longInjective_raw_last_cons,longInjective_raw_last_births_cons,longInjective_fresh_cons_iff]
      obtain ⟨s,f⟩ := a
      simp only [longInjectiveTrunkOffers,degreeGateFirstOffers,degreeGateFirstChildren,
        mem_filter,mem_erase,List.mem_toFinset,List.length_cons,Nat.succ_inj,
        degreeGateAllowedWord]
      tauto

theorem longInjective_decorated_raw_births {G : Graph} {T : Finset Offer}
    (hw : ∀ t∈T,Eligible G t) (D : List (OffNativeTrunkStep G T)) :
    ∀ e f,offNativeTrunkChain hw e D f →
      longInjectiveRawBirths e.val (D.map OffNativeTrunkStep.raw)=longInjectiveTrunkBirths D := by
  induction D with
  | nil => intro e f h; rfl
  | cons a D ih =>
    intro e f h
    rw [List.map_cons,longInjective_raw_births_cons]
    change degreeGateThird e.val a.face.val::longInjectiveRawBirths a.finish.val (D.map OffNativeTrunkStep.raw)=_
    rw [←h.1,ih a.finish f h.2.2.2.2]
    rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
