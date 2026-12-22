module

public import CriticalQuerySupercriticalBallPin
public import CriticalQuerySeededReferenceConditionalLaw
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_reference_conditioned_ball_tail
    (R S : Finset V) (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆S)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) (A : (↥Z→Bool)→Prop)
    (hA : 0<eventProb (bitField (E:=↥Z) q hq h1) A) (d H : ℕ) (hH : 0<H) :
    let P := bitField (E:=Finset V) q hq h1
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    eventProb Q (fun x=>H<(nativePeelBall (referenceRosterGraph R x) d S).card)≤
      (S.card:ℝ)*(∑ j : Fin (d+1),((Fintype.card V:ℝ)*q)^j.val)/H := by
  intro P Q
  let B (x : Finset V→Bool) := H<(nativePeelBall (referenceRosterGraph R x) d S).card
  change eventProb Q B≤_
  rw [seeded_eventProb_filter]
  unfold Q
  rw [nativeConditionalFiniteLaw_event]
  have hC : (fun x=>seededPinClause A x ∧ x∈univ.filter B)=(fun x=>seededPinClause A x∧B x) := by
    funext x
    simp
  rw [hC,seeded_pin_probability]
  have hh := native_reference_ball_event_pin_factor R S Z hZ q hq h1 A d (fun F=>H<F.card)
  change eventProb P (fun x=>seededPinClause A x∧B x)=_ at hh
  rw [hh,mul_div_cancel_left₀ _ hA.ne']
  have hM := native_reference_ball_expected_size R S d q hq h1
  have hL : eventProb P B*(H:ℝ)≤pathMean P
      (fun x=>((nativePeelBall (referenceRosterGraph R x) d S).card:ℝ)) := by
    unfold eventProb pathMean
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    by_cases h : B x
    · simp only [h,ite_true]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show H≤_ from h.le)) (P.nonneg _)
    · simp only [h,ite_false,zero_mul]
      exact mul_nonneg (P.nonneg _) (Nat.cast_nonneg _)
  exact (le_div_iff₀ (show (0:ℝ)<H by exact_mod_cast hH)).mpr (hL.trans hM)

#print axioms native_reference_conditioned_ball_tail
end
end JSP960.CriticalQuery.FixedSample

