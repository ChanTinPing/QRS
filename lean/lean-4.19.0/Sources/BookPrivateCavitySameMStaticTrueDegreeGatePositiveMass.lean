module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixedCalibratedWitness
public import BookJointSurvivalTimedIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_strict_spine_clock_pos (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (W : DegreeGateWord) (q : DegreeGateWordOffer)
    (hs : DegreeGatePositiveSpine C s W) (hq : DegreeGateStrictCone q W) :
    0<C q := by
  induction W generalizing C s q with
  | nil =>
    obtain ⟨r,V,he⟩ := hq
    have hN := congrArg List.length he
    simp at hN
  | cons a W ih =>
    obtain ⟨t,y⟩ := a
    obtain ⟨V,u⟩ := q
    obtain ⟨r,L,hL⟩ := hq
    cases V with
    | nil =>
      change (u,r)::L=(t,y)::W at hL
      have he : u=t := congrArg Prod.fst (List.cons.inj hL).1
      subst u
      exact hs.1
    | cons b V =>
      change b::((V++[(u,r)])++L)=(t,y)::W at hL
      obtain ⟨hb,hTail⟩ := List.cons.inj hL
      subst b
      exact ih (C∘degreeGatePrependCandidate [(t,y)]) (C ([],t)) (V,u) hs.2.2
        ⟨r,L,(List.cons.inj hL).2⟩

theorem degree_gate_positive_clock_restriction {X : Type*} [DecidableEq X]
    (τ q : X) (a : ℝ≥0∞) :
    (degreeGateFixedTypeClock τ a q).restrict (Set.Ioi 0) =
      (1-(if q=τ then a else 0)) • clockMeasure := by
  have hsub : Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 := fun _ hx=>hx.1
  have hClock : clockMeasure.restrict (Set.Ioi 0)=clockMeasure := by
    unfold clockMeasure
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_right.mpr hsub]
  rw [degreeGateFixedTypeClock,degreeGateZeroClock,Measure.restrict_add,Measure.restrict_smul,
    Measure.restrict_smul,restrict_dirac]
  norm_num [hClock]

theorem degree_gate_pi_scalar {I : Type*} [Fintype I] (a : I→ℝ≥0∞) (ha : ∀ i,a i≤1) :
    (Measure.pi fun i=>a i • clockMeasure) =
      (∏ i,a i) • (Measure.pi fun _ : I=>clockMeasure) := by
  haveI : ∀ i,IsFiniteMeasure (a i • clockMeasure) := fun i=>⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact (ha i).trans_lt ENNReal.one_lt_top⟩
  refine Measure.pi_eq (fun S _=>?_)
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,←Finset.prod_mul_distrib]
  congr 1

/-- All strictly positive marked ancestors have regular continuous clocks.
After restricting to the path domain, the gated zero atoms disappear and
each residual scalar is at most one. -/
theorem degree_gate_positive_path_remove_atoms {I X : Type*} [Fintype I] [DecidableEq X]
    (τ : X) (tag : I→X) (a : ℝ≥0∞) [Fact (a≤1)]
    (A : Set (I→ℝ)) (hA : MeasurableSet A) (hPos : ∀ x∈A,∀ i,0<x i)
    (F : (I→ℝ)→ℝ≥0∞) :
    (∫⁻ x in A,F x ∂(Measure.pi fun i=>degreeGateFixedTypeClock τ a (tag i))) ≤
      ∫⁻ x in A,F x ∂(Measure.pi fun _ : I=>clockMeasure) := by
  let R := Set.univ.pi (fun _ : I=>Set.Ioi (0:ℝ))
  have hR : MeasurableSet R := MeasurableSet.univ_pi (fun _=>measurableSet_Ioi)
  have hAR : A⊆R := by simpa [R,Set.subset_def] using hPos
  let ν := Measure.pi fun i=>degreeGateFixedTypeClock τ a (tag i)
  change (∫⁻ x,F x ∂ν.restrict A)≤_
  rw [←inter_eq_left.mpr hAR,←Measure.restrict_restrict hA]
  rw [inter_eq_left.mpr hAR]
  have hν : ν.restrict R = Measure.pi fun i=>(1-(if tag i=τ then a else 0)) • clockMeasure := by
    dsimp [ν,R]
    rw [Measure.restrict_pi_pi]
    simp_rw [degree_gate_positive_clock_restriction]
  rw [hν,degree_gate_pi_scalar _ (fun _=>tsub_le_self),Measure.restrict_smul,lintegral_smul_measure]
  exact mul_le_of_le_one_left' (Finset.prod_le_one' (fun _ _=>tsub_le_self))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
