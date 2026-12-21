module

public import SATReverseMarkedReadout
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER

open BayesProof
variable {d : ℕ} {Γ : SignedReports d}

theorem dead_size {n : ℕ} (hn : n ≠ 3) (r : Fin n → Letter d) :
    (nativeLiteralWordSides d).law true {⟨n,r⟩} = 0 := by
  let _ : MeasurableSingletonClass (CountedReport (Letter d)) := countedReport_singleton
  rw [nativeLiteralWordSides_apply_clause,actualClauseSignedWordLaw,
    _root_.smul_apply,smul_eq_mul,Measure.map_apply (actualClauseSignedWord_measurable d)
      (measurableSet_singleton _)]
  have he : actualClauseSignedWord d ⁻¹' ({⟨n,r⟩} : Set (CountedReport (Letter d))) = ∅ := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,notMem_empty,iff_false]
    intro h
    exact hn (congrArg Sigma.fst h.symm)
  rw [he,measure_empty,mul_zero]

theorem clause_port_integral (d : ℕ) (g : SignalPort d → ℝ≥0∞) :
    (∫⁻ p,g p ∂wordAtDepth d true) =
      ∑' i : Fin 3,∑' r : Fin 3 → Letter d,
      g ⟨⟨3,r⟩,i⟩ * wordRate d true ⟨3,fun _=>false⟩ r := by
  rw [lintegral_countable',← (wordPortEquiv (Letter d)).tsum_eq,(_root_.tsum_sigma' (α := ENNReal))]
  change (∑' r : CountedReport (Letter d),∑' i : Fin r.1,
    g ⟨r,i⟩ * atWordPortLaw ((nativeLiteralWordSides d).law true) {⟨r,i⟩}) = _
  simp only [atWordPort_singleton]
  rw [(_root_.tsum_sigma' (α := ENNReal)),tsum_eq_single 3]
  · rw [(_root_.tsum_comm (α := ENNReal))]
    refine tsum_congr fun r=>tsum_congr fun i=>?_
    rw [wordRate,ite_eq_left (show publicSigns true (⟨3,r⟩ : CountedReport (Letter d)) = fun _=>false from rfl)]
  · intro n hn
    exact (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr fun r=>(_root_.tsum_eq_zero_iff (α := ENNReal)).mpr fun i=>by
      rw [dead_size hn r,mul_zero]

theorem screenSum_image (h : CountableFixed d Γ) (E : FullReader Γ)
    (w : Letter d → ℝ≥0∞) :
    screenSum (h.reply true) w =
      Measure.sum fun i : Fin 3=>(row Γ true (fun _=>false) i w).map
        (E.F true 3 (fun _=>false) i) := by
  ext T hT
  rw [screenSum_ports h E w hT,clause_port_integral,Measure.sum_apply _ hT]
  refine tsum_congr fun i=>?_
  rw [Measure.map_apply (E.meas _ _ _ _) hT,row,Measure.sum_apply _ ((E.meas _ _ _ _) hT)]
  refine tsum_congr fun r=>?_
  change w (r i) * ((tiltedInputs Γ true ⟨⟨3,r⟩,i⟩).map
    (E.F true 3 (fun _=>false) i)) T * _ = _
  rw [Measure.map_apply (E.meas _ _ _ _) hT,_root_.smul_apply,smul_eq_mul]
  ac_rfl

#print axioms screenSum_image
end Response.SATModel.ReverseReport.Cavity
