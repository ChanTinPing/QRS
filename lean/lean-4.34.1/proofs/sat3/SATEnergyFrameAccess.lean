module

public import SATEnergyFrameDensity
public import SATEnergyCountableUltrafilter
@[expose] public section

noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Filter Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn ReverseReport
set_option maxHeartbeats 640000
set_option maxRecDepth 5000

/-- A diagonal cofinal family preserving the order of all three cutoffs. -/
theorem diagonal_rate {I : Type} (F : Filter I) (m D N : I → ℕ)
    (h : Tendsto (fun i => (m i,D i,N i)) F threeCutoff)
    (a : ℕ → ℕ → ℕ → ℝ) (b : ℕ → ℕ → ℝ) (L : ℝ)
    (hlim : ∀ᶠ t : ℕ in atTop, Tendsto (b t) atTop (𝓝 L))
    (happ : ∀ t, ∀ᶠ j : ℕ in atTop, Tendsto (a t j) atTop (𝓝 (b t j))) :
    Tendsto (fun i => a (m i) (D i) (N i)) F (𝓝 L) := by
  suffices hh : Tendsto (fun z : ℕ × ℕ × ℕ => a z.1 z.2.1 z.2.2) threeCutoff (𝓝 L) from
    hh.comp h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [threeCutoff,eventually_curry_iff]
  filter_upwards [hlim] with t ht
  rw [eventually_curry_iff]
  filter_upwards [happ t,Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)] with j hj hd
  filter_upwards [Metric.tendsto_nhds.mp hj (ε/2) (half_pos hε)] with k hk
  exact (dist_triangle (a t j k) (b t j) L).trans_lt ((add_lt_add hk hd).trans_eq (add_halves ε))

variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
variable {I : Type} {F : Filter I} (m D N : I → ℕ)
    [nz : ∀ i, NeZero (MacroN d e (m i) (N i))]
    (ok : ∀ i, ActualProfileSlack d (D i) (N i) (keepReport d e (m i)))

def nativeTable (x : I) :=
  fittedFrame d (D x) (N x) (keep_meas d e (m x)) (ok x)

theorem nativeTable_cl_eq (x : I) (w : CountedReport (Bool × Payload (m x))) :
    (nativeTable m D N ok x).clCount w =
      copies (typedCeil (N x) (actualClWordRates d (keepReport d e (m x)))) exactClauseWord w := by
  dsimp only [nativeTable,fittedFrame]
  apply clCount_table

theorem nativeTable_vr_eq (x : I) (w : CountedReport (Bool × Payload (m x))) (hw : 0 < w.1) :
    (nativeTable m D N ok x).vrCount w =
      copies (actualVariableRoundedRows d (D x) (N x) (keepReport d e (m x)))
        (actualVariableRowsWithDeficit (D x)) w := by
  dsimp only [nativeTable,fittedFrame]
  apply vrCount_table
  exact hw
theorem clCount_limit (h : Tendsto (fun i => (m i,D i,N i)) F threeCutoff)
    (w : CountedReport (SignedLiteralEdgeReport d)) (hw : w.1 = 3) :
    Tendsto (fun x : I =>
      ((nativeTable m D N ok x).clCount (rawRead (keep d e (m x)) w) : ℝ) / (N x)) F
      (𝓝 ((actualClauseSignedWordLaw d).real {w})) := by
  simp_rw [nativeTable_cl_eq]
  apply diagonal_rate F m D N
    h (fun m _ N => (copies (typedCeil N (actualClWordRates d (keepReport d e m)))
      exactClauseWord (rawRead (keep d e m) w) : ℝ) / N)
    (fun m _ => (cutActualClauseLaw d (keepReport d e m)).real {rawRead (keep d e m) w})
  · filter_upwards [retained_mass e (actualClauseSignedWordLaw d) w] with m hm
    have he : (cutActualClauseLaw d (keepReport d e m)).real {rawRead (keep d e m) w} =
        (actualClauseSignedWordLaw d).real {w} := hm
    rw [← he]
    exact tendsto_const_nhds
  · exact fun t => Eventually.of_forall fun _ =>
      actual_copies_clause (keepReport d e t) (rawRead (keep d e t) w) hw

theorem vrCount_limit (h : Tendsto (fun i => (m i,D i,N i)) F threeCutoff)
    (w : CountedReport (SignedLiteralEdgeReport d)) (hw : 0 < w.1) :
    Tendsto (fun x : I =>
      ((nativeTable m D N ok x).vrCount (rawRead (keep d e (m x)) w) : ℝ) / (N x)) F
      (𝓝 ((actualVariableSignedWordLaw d).real {w})) := by
  simp_rw [fun x => nativeTable_vr_eq m D N ok x (rawRead (keep d e (m x)) w) hw]
  apply diagonal_rate F m D N
    h (fun m D N => (copies (actualVariableRoundedRows d D N (keepReport d e m))
      (actualVariableRowsWithDeficit D) (rawRead (keep d e m) w) : ℝ) / N)
    (fun m D => (cutActualVariableLaw d D (keepReport d e m)).real {rawRead (keep d e m) w})
  · filter_upwards [retained_mass e (actualVariableSignedWordLaw d) w] with m hm
    rw [← hm]
    exact split_limit (keep_meas d e m) (rawRead (keep d e m) w)
  · intro t
    filter_upwards [eventually_ge_atTop w.1] with D hD
    exact actual_copies_variable (keep_meas d e t) D (rawRead (keep d e t) w) hD

#print axioms clCount_limit
#print axioms vrCount_limit
end Response.SATModel.EnergyBridge.WindowTrace
