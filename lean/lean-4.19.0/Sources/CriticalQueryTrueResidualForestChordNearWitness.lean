module

public import CriticalQueryTrueResidualForestChordWitnessRepActual
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem forest_step_ball_self (A : V→Finset V) (a : V) (R : ℕ) :
    a∈forestStepBall A a R := forest_step_ball_mono A a 0 R (Nat.zero_le _) (mem_singleton_self _)

/-- Strong separation stated on the fixed witness slots implies both
the distinct endpoints and the old physical spacing assumptions. -/
theorem forest_good_slots_unpack (A : V→Finset V) (R m : ℕ)
    (F : Finset (V×V)) (hm : F.card=m)
    (h : ∀ i j : Fin m×Bool,i≠j →
      forestChordWitnessSlots m F hm j∉forestStepBall A (forestChordWitnessSlots m F hm i) R) :
    (∀ i∈(F.image Prod.fst∪F.image Prod.snd),∀ j∈(F.image Prod.fst∪F.image Prod.snd),i≠j →
      j∉forestStepBall A i R) ∧
    (∀ x∈F,∀ s,∀ y∈F,∀ t,(x,s)≠(y,t) →
      forestPairSlots Prod.fst Prod.snd x s≠forestPairSlots Prod.fst Prod.snd y t) := by
  classical
  constructor
  · intro i hi j hj hn
    obtain ⟨a,ha⟩:=(forest_chord_witness_slots_endpoint m F hm i).mp hi
    obtain ⟨b,hb⟩:=(forest_chord_witness_slots_endpoint m F hm j).mp hj
    rw [←ha,←hb]
    exact h a b (fun he=>hn (ha.symm.trans ((congrArg (forestChordWitnessSlots m F hm) he).trans hb)))
  · intro x hx s y hy t hxy he
    obtain ⟨a,ha⟩:=(forestChordWitnessOrd m F hm).surjective ⟨x,hx⟩
    obtain ⟨b,hb⟩:=(forestChordWitnessOrd m F hm).surjective ⟨y,hy⟩
    have hn : (a,s)≠(b,t) := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      apply hxy
      exact Prod.ext ((congrArg Subtype.val ha).symm.trans
        ((congrArg (fun v=>((forestChordWitnessOrd m F hm) v).val) h1).trans
          (congrArg Subtype.val hb))) h2
    have hh : forestChordWitnessSlots m F hm (a,s)=forestChordWitnessSlots m F hm (b,t) := by
      unfold forestChordWitnessSlots
      rw [ha,hb]
      exact he
    exact h (a,s) (b,t) hn (hh ▸ forest_step_ball_self A _ R)

theorem forest_near_witness_family_count {I W : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq W] (A : V→Finset V) (R B : ℕ)
    (hB : ∀ v,(forestStepBall A v R).card≤B)
    (S : Finset W) (code : W→I→V) (hInj : Set.InjOn code (↑S : Set W)) :
    (S.filter (fun w=>¬∀ i j,i≠j → code w j∉forestStepBall A (code w i) R)).card≤
      Fintype.card I^2*(Fintype.card V^(Fintype.card I-1)*B) := by
  classical
  have h := forest_count_any_near_coordinate (I:=I) A R B hB
  refine le_trans ?_ h
  apply card_le_card_of_injOn code _ (hInj.mono (fun w hw=>(mem_filter.mp hw).1))
  intro w hw
  have hN := (mem_filter.mp hw).2
  push Not at hN
  let : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  exact mem_filter.mpr ⟨mem_univ _,hN⟩
end
end JSP960.CriticalQuery.FixedSample
