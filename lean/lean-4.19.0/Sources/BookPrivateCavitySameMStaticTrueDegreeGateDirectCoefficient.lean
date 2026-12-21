module

public import BookPrivateCavitySameMStaticTrueDegreeGateCoordinateIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

def degreeGateRosterForce {I : Type*} [DecidableEq I] (S : Finset I) (x : I→ℝ) (i : I) : ℝ :=
  if i∈S then 0 else x i

def degreeGateDirectPay (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (S : Finset ↥(degreeGateDirectRoster T d e p)) : ℝ :=
  ∫ x,degreeGateTruth (degreeGateDirectSurvives T d e p
    (degreeGateDirectTapeExtend T d e p (degreeGateRosterForce S x)) s)
    ∂(Measure.pi fun _ : ↥(degreeGateDirectRoster T d e p)=>clockMeasure)

theorem degree_gate_direct_marked_coefficient_eq (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [ha : Fact (a≤1)]
    (s : ℝ) (m n : ↥(degreeGateDirectRoster T d e p)) :
    let U := degreeGateDirectRoster T d e p
    let A := (Finset.univ.filter fun q : ↥U=>q.1.2=τ).erase m |>.erase n
    degreeGateMean (degreeGateDelta m (degreeGateDelta n (degreeGateDirectPay T d e p s)))
        A.toList ∅ a.toReal =
      ∫ x,degreeGateSecondBit (fun i j=>degreeGateTruth
        (degreeGateDirectSurvives T d e p
          (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s))
        ∂(Measure.pi fun q : ↥U=>degreeGateMarkedClock τ a m.1 n.1 q.1) := by
  intro U A
  let g (x : ↥U→ℝ) (i j : Bool) := degreeGateTruth
    (degreeGateDirectSurvives T d e p
      (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s)
  let F (x : ↥U→ℝ) := degreeGateSecondBit (g x)
  have hg (i j : Bool) : Measurable (fun x=>g x i j) := by
    let E := {x : ↥U→ℝ | degreeGateDirectSurvives T d e p
      (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m.1 n.1 i j) s}
    have hE : MeasurableSet E :=
      degree_gate_measurable_direct_survives T d e p _ _ measurable_const (fun q=>
        degree_gate_toggle_clock_measurable _
          (degree_gate_measurable_direct_tape_extend T d e p) m.1 n.1 q i j)
    change Measurable (E.indicator (fun _=>(1:ℝ)))
    exact measurable_const.indicator hE
  have hF : Measurable F :=
    (((hg true true).sub (hg true false)).sub (hg false true)).add (hg false false)
  have hFu (x : ↥U→ℝ) : |F x|≤2 := degree_gate_truth_mixed_abs_le _
  have hC : ∀ q : ↥U,degreeGateMarkedClock τ a m.1 n.1 q.1 =
      degreeGateZeroClock (if q∈A then a else 0) := by
    intro q
    have hm : q.1=m.1 ↔ q=m := ⟨Subtype.ext,fun h=>congrArg Subtype.val h⟩
    have hn : q.1=n.1 ↔ q=n := ⟨Subtype.ext,fun h=>congrArg Subtype.val h⟩
    unfold degreeGateMarkedClock degreeGateMarkWeight
    simp only [hm,hn]
    have hA : q∈A ↔ q≠n ∧ q≠m ∧ q.1.2=τ := by simp [A]
    rw [if_congr hA rfl rfl]
    congr 1
    by_cases hm' : q=m <;> by_cases hn' : q=n <;> simp [hm',hn']
  change (_ : ℝ)=(∫ x,F x ∂(Measure.pi fun q : ↥U=>degreeGateMarkedClock τ a m.1 n.1 q.1))
  simp_rw [hC]
  rw [degree_gate_integral_finite_bern A a ha.out F hF 2 hFu]
  congr 1
  funext S
  let μ := Measure.pi (fun _ : ↥U=>clockMeasure)
  let pay := degreeGateDirectPay T d e p s
  have hCompose (i j : Bool) (x : ↥U→ℝ) :
      degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p (degreeGateRosterForce S x))
        m.1 n.1 i j =
      degreeGateDirectTapeExtend T d e p (degreeGateRosterForce
        (if j then insert n (if i then insert m S else S) else
          (if i then insert m S else S)) x) := by
    funext q
    by_cases hq : q∈degreeGateDirectRoster T d e p
    · let z : ↥U := ⟨q,hq⟩
      have hm : q=m.1 ↔ z=m := ⟨fun h=>Subtype.ext (show z.1=m.1 from h),fun h=>congrArg Subtype.val h⟩
      have hn : q=n.1 ↔ z=n := ⟨fun h=>Subtype.ext (show z.1=n.1 from h),fun h=>congrArg Subtype.val h⟩
      unfold degreeGateTwoMarkClock
      simp only [hm,hn]
      cases i <;> cases j <;> by_cases hM : z=m <;> by_cases hN : z=n <;>
        simp [degreeGateDirectTapeExtend,hq,degreeGateRosterForce,mem_insert,hM,hN,z] <;>
        split_ifs <;> simp_all
    · have hM : q≠m.1 := fun h=>hq (h.symm ▸ m.2)
      have hN : q≠n.1 := fun h=>hq (h.symm ▸ n.2)
      simp [degreeGateTwoMarkClock,hM,hN,degreeGateDirectTapeExtend,hq]
  have hF4 (i j : Bool) : Integrable (fun x=>g (degreeGateRosterForce S x) i j) μ := by
    have hA : Measurable (degreeGateRosterForce S) := by
      apply measurable_pi_lambda
      intro q
      by_cases h : q∈S
      · simp [degreeGateRosterForce,h]
      · simpa [degreeGateRosterForce,h] using measurable_pi_apply q
    apply (integrable_const 1).mono' ((hg i j).comp hA).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    change |g (degreeGateRosterForce S x) i j|≤1
    have h : (0:ℝ)≤g (degreeGateRosterForce S x) i j ∧ g (degreeGateRosterForce S x) i j≤1 :=
      degree_gate_truth_bounds _
    rw [abs_of_nonneg h.1]
    exact h.2
  have hPi (i j : Bool) : (∫ x,g (degreeGateRosterForce S x) i j ∂μ)=
      pay (if j then insert n (if i then insert m S else S) else (if i then insert m S else S)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by dsimp [g]; rw [hCompose])
  rw [degree_gate_delta_delta]
  change pay (insert n (insert m S))-pay (insert m S)-pay (insert n S)+pay S =
    ∫ x,F (degreeGateRosterForce S x) ∂μ
  let u (i j : Bool) := fun x=>g (degreeGateRosterForce S x) i j
  change _ = ∫ x,(u true true-u true false-u false true+u false false) x ∂μ
  have hI (i j : Bool) : Integrable (u i j) μ := hF4 i j
  have A₁ := integral_add (((hI true true).sub (hI true false)).sub (hI false true)) (hI false false)
  have A₂ := integral_sub ((hI true true).sub (hI true false)) (hI false true)
  have A₃ := integral_sub (hI true true) (hI true false)
  have hSum : (∫ x,(u true true-u true false-u false true+u false false) x ∂μ)=
      (∫ x,u true true x ∂μ)-(∫ x,u true false x ∂μ)-
        (∫ x,u false true x ∂μ)+(∫ x,u false false x ∂μ) := by
    exact A₁.trans (congrArg (fun x=>x+(∫ x,u false false x ∂μ))
      (A₂.trans (congrArg (fun x=>x-(∫ x,u false true x ∂μ)) A₃)))
  rw [hSum]
  change _ = (∫ x,g (degreeGateRosterForce S x) true true ∂μ) -
    (∫ x,g (degreeGateRosterForce S x) true false ∂μ) -
    (∫ x,g (degreeGateRosterForce S x) false true ∂μ) +
    (∫ x,g (degreeGateRosterForce S x) false false ∂μ)
  rw [hPi,hPi,hPi,hPi]
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
