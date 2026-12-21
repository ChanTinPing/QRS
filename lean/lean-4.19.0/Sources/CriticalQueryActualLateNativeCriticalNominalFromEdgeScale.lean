module

public import CriticalQueryActualLateNativeCriticalSignedComplete
public import CriticalQueryActualLateNativeCriticalDeterministicCalibration
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

/-! Deterministic nominal *sample size* from scalar concentration of the
real terminal edge count. The reference still uses the observed density. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

/-- The count of unoriented physical edges in the actual terminal graph. -/
def nativeActualTerminalEdges (n : ℕ) (z : OriginalRank n) : ℝ :=
  ((terminalSampleHost n z).edgeFinset.card : ℝ)

/-- Exact conversion, with no asymptotic normalization or idealized host. -/
theorem native_terminal_mean_degree_times_n (n : ℕ) (hn : 0<n) (z : OriginalRank n) :
    (n:ℝ)*FixedRawHostWindow.mean (terminalSampleHost n z)=2*nativeActualTerminalEdges n z := by
  let G := terminalSampleHost n z
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hSum := forest_actual_mean_degree_eq (univ : Finset (Fin n)) G
    (by simpa only [card_univ,Fintype.card_fin] using hn')
  simp only [mem_univ,card_univ,Fintype.card_fin] at hSum
  simp_rw [degreeReal_eq_forest_univ_degree] at hSum
  change (n:ℝ)*forestActualMeanDegree univ G=2*(G.edgeFinset.card:ℝ)
  rw [←hSum]
  have hDegree (x : Fin n) : degreeReal G x=(G.degree x:ℝ) := by
    change ((univ.filter (fun y=>G.Adj x y)).card:ℝ)=(G.neighborFinset x).card
    have h : univ.filter (fun y=>G.Adj x y)=G.neighborFinset x := by
      ext y
      simp
    rw [h]
  simp_rw [hDegree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

def nativeNominalEdgeBiasBad (C : ℝ) (n : ℕ) (z : OriginalRank n) : Bool :=
  decide (C*(n:ℝ)^(4/3:ℝ)< |nativeActualTerminalEdges n z-(n:ℝ)*nativeDegreeScale n/2|)

theorem native_nominal_bias_bad_eq_edge_bias_bad
    (n : ℕ) (hn : 0<n) (z : OriginalRank n) (C : ℝ) :
    nativeNominalBiasBad C n z=nativeNominalEdgeBiasBad (C/2) n z := by
  let N := (n:ℝ)
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let S := nativeDegreeScale n
  let M := nativeActualTerminalEdges n z
  have h0 : 0<N := by unfold N; exact_mod_cast hn
  have hD : N*D=2*M := native_terminal_mean_degree_times_n n hn z
  have hAbs : N*|D-S|=2*|M-N*S/2| := by
    rw [←abs_of_pos h0,←abs_mul,abs_of_pos h0,mul_sub,hD,
      show 2*M-N*S=2*(M-N*S/2) by ring,abs_mul]
    norm_num
  have hPower : N*(√N)^(2/3:ℝ)=N^(4/3:ℝ) := by
    calc
      _=N*N^(1/3:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_mul h0.le]; norm_num
      _=N^(1:ℝ)*N^(1/3:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add h0]; norm_num
  have hThresh : N*(C*(√N)^(2/3:ℝ))=2*(C/2*N^(4/3:ℝ)) := by
    calc
      _=C*(N*(√N)^(2/3:ℝ)) := by ring
      _= _ := by rw [hPower]; ring
  apply Bool.eq_iff_iff.mpr
  unfold nativeNominalBiasBad nativeNominalEdgeBiasBad
  simp only [decide_eq_true_eq]
  change C*(√N)^(2/3:ℝ)< |D-S| ↔ C/2*N^(4/3:ℝ)< |M-N*S/2|
  rw [←mul_lt_mul_left h0,hThresh,hAbs]
  constructor <;> intro h <;> linarith only [h]

/-- This hypothesis is used only for deterministic centering, not for
the unconditional density-tuned theorem. -/
abbrev nativeNominalEdgePrecision : Prop :=
  ∀ C>0, Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeNominalEdgeBiasBad C n))
    atTop (𝓝 0)

theorem native_0795_nominal_size_actual_density_tv_given_edge_precision (t : ℝ)
    (hM : nativeNominalEdgePrecision) :
    let k := fun (n : ℕ) (_ : OriginalRank n)=>nativeNominalCriticalSize n t
    Tendsto (fun n=>halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n))
      atTop (𝓝 0) := by
  apply native_0795_deterministic_nominal_size_actual_density_tv t native_0795_actual_terminal_energy_small
  intro ε hε
  refine ⟨2,?_⟩
  filter_upwards [(hM 1 one_pos).eventually (eventually_le_nhds hε),
    eventually_ge_atTop (1:ℕ)] with n h hN
  have he : nativeNominalBiasBad 2 n=nativeNominalEdgeBiasBad 1 n := by
    funext z
    simpa only [show (2:ℝ)/2=1 by norm_num] using
      (native_nominal_bias_bad_eq_edge_bias_bad n (by omega) z 2)
  rwa [he]

#print axioms native_terminal_mean_degree_times_n
#print axioms native_nominal_bias_bad_eq_edge_bias_bad
#print axioms native_0795_nominal_size_actual_density_tv_given_edge_precision
end
end JSP960.CriticalQuery.FixedSample

