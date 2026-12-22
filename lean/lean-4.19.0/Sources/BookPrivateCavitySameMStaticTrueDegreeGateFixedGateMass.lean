module

public import BookPrivateCavitySameMStaticTrueDegreeGateGateRankEvent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly
open scoped Classical ENNReal BigOperators
noncomputable section

instance degreeGateClockNoAtoms : NullSingletonClass clockMeasure := by
  unfold clockMeasure
  infer_instance

theorem degree_gate_clock_cube_window (I : Type*) [Fintype I] :
    ∀ᵐ z : I→ℝ ∂(JSP960.PriorityClockLaw.clockMeasure (I:=I) clockMeasure),
      ∀ i,z i∈Set.Ioc 0 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  change (Measure.pi fun _ : I=>clockMeasure)
    ((fun z : I→ℝ => z i) ⁻¹' ((Set.Ioc (0:ℝ) 1)ᶜ))=0
  apply Measure.pi_eval_preimage_null
  rw [clockMeasure,Measure.restrict_apply (measurableSet_Ioc.compl)]
  simp

theorem degree_gate_rank_probability_card {I : Type*} [Fintype I] {k : ℕ}
    (e : Fin k ≃ I) (P : (Fin k ≃ I)→Prop) [DecidablePred P] :
    prob (rankOutcomeLaw e) (fun π=>decide (P π)) =
      ((((rankOutcomeLaw e).outcomes.filter P).card : ℝ))*(k.factorial:ℝ)⁻¹ := by
  simp only [prob,rankOutcomeLaw,bit,decide_eq_true_eq]
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem degree_gate_positiveRank_mass (G : DegreeGateCoverChart) (S : Finset Offer) :
    ((JSP960.PriorityClockLaw.clockMeasure clockMeasure) (degreeGatePositiveRankEvent G S)).toReal =
      degreeGateRankMass G.roster (degreeGateFiltered G.graph S).toFinset (0,1) (fun _=>true) := by
  let I := {t // t∈G.roster}
  let k := Fintype.card I
  let F (ρ : Fin k ≃ I) :=
    (0,1)∈degreeGateSetScan (fun _=>true) (List.ofFn fun i=>(ρ i).1) (degreeGateFiltered G.graph S).toFinset
  let e := (Fintype.equivFin I).symm
  let A := (rankOutcomeLaw e).outcomes.filter F
  have h := JSP960.PriorityClockLaw.measure_rankingEvent clockMeasure A
  change ((JSP960.PriorityClockLaw.clockMeasure clockMeasure)
    (JSP960.PriorityClockLaw.rankingEvent A)).toReal=
      prob (rankOutcomeLaw e) (degreeGateRankProbe Subtype.val (degreeGateFiltered G.graph S).toFinset (0,1) (fun _=>true))
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  have hCard := degree_gate_rank_probability_card e F
  have hFun : degreeGateRankProbe Subtype.val (degreeGateFiltered G.graph S).toFinset (0,1) (fun _=>true)
      = (fun ρ : Fin k ≃ I => decide (F ρ)) := by
    funext ρ
    apply Bool.eq_iff_iff.mpr
    simp only [degreeGateRankProbe,decide_eq_true_eq]
    rfl
  rw [hFun,hCard]

theorem degree_gate_fixed_gate_clock_mass (u v : ℕ) (s0 : Offer) (T : Finset Offer)
    (d : ℕ) (τ : Offer) (S : Finset Offer) :
    let G := degreeGateLayers T (degreeGateCoverStart u v s0) d
    ∀ (_ : S⊆degreeGateSameType G τ),
    ((JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      ((fun z : {t // t∈G.roster}→ℝ=>fun t=>if t.1∈S then 0 else z t) ⁻¹'
        degreeGateActualClockSurvival u v s0 T d)).toReal =
      degreeGateRankMass G.roster (degreeGateFiltered G.graph S).toFinset (0,1) (fun _=>true) := by
  intro G hS
  rw [←degree_gate_positiveRank_mass]
  congr 1
  apply measure_congr
  filter_upwards [degree_gate_clock_cube_window {t // t∈G.roster},
    JSP960.PriorityClockLaw.ae_injective (I:={t // t∈G.roster}) clockMeasure] with z hWin hN
  exact degree_gate_clock_event_fixed_gate u v s0 T d τ S hS z hWin hN
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
