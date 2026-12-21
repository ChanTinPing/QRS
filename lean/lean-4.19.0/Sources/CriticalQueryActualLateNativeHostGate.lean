module

public import CriticalQueryActualLateNativeHostDegrees
public import TerminalDegreeActualPolynomial
public import CriticalQueryTrueResidualForestTerminalSpectralMean
@[expose] public section

/-! Verified polynomial degree gate and deterministic extraction for
the same actual terminal rank used by the FIFO. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival GlobalRankLaw HistoryExpectation
open scoped Topology
noncomputable section

def terminalHostDegreeRadius (n : ℕ) : ℝ := 8*(n:ℝ)^(-terminalUniformDegreeExponent)

def terminalHostDegreeBad (n : ℕ) (r : OriginalRank n) : Bool :=
  t4ClassicalBit (∃ u : Fin n,terminalHostDegreeRadius n*nativeDegreeScale n <
    |degreeReal (terminalSampleHost n r) u-nativeDegreeScale n|)

attribute [local irreducible] physicalCompleteOffers physicalCompleteGraph
  actualRankLaw terminalSampleHost greedyMean nativeTerminalDegreeBad

theorem terminal_host_degree_bad_small (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostDegreeBad n)≤2*(n:ℝ)^(-k) := by
  filter_upwards [native_terminal_uniform_degree_polynomial k hk] with n h
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let δ := terminalHostDegreeRadius n
  let b := nativeDegreeScale n
  let lo := (1-δ)*b
  let hi := (1+δ)*b
  let P := actualRankLaw T
  let q := fun G=>nativeTerminalDegreeBad n lo hi G
  have h' : greedyMean T (fun G=>bit (q G)) g.length g≤2*(n:ℝ)^(-k) := h
  rw [←actual_rank_terminal_query_eq_uniform_deletion T g (completeInitial_nodup n) q g.length le_rfl] at h'
  refine (prob_mono_on P _ _ (fun r _ hr=>?_)).trans h'
  obtain ⟨u,hu⟩ := (t4ClassicalBit_iff _).mp hr
  change δ*b < |degreeReal (terminalSampleHost n r) u-b| at hu
  rw [native_terminal_host_degree_exact] at hu
  unfold q nativeTerminalDegreeBad
  apply (t4ClassicalBit_iff _).mpr
  use u
  rcases (lt_abs.mp hu) with hU|hL
  · right
    change (1+δ)*b≤_
    linarith
  · left
    change _≤(1-δ)*b
    linarith

theorem terminal_host_degree_gate_extract {n : ℕ} (hn : 0<n) (r : OriginalRank n)
    (h : terminalHostDegreeBad n r=false) (hR : terminalHostDegreeRadius n≤1/4) :
    let G := terminalSampleHost n r
    let D := forestActualMeanDegree (univ : Finset (Fin n)) G
    let b := nativeDegreeScale n
    let κ := terminalHostDegreeRadius n
    (1-κ)*b≤D ∧ D≤(1+κ)*b ∧ 0<D ∧
    (∀ v,D/2≤degreeReal G v ∧ degreeReal G v≤2*D) ∧
    terminalRelativeDegreeVariance G≤(3*κ)^2 := by
  dsimp only
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hB : 0<nativeDegreeScale n := Real.sqrt_pos.mpr (by
    have h : 0<(n:ℝ) := by exact_mod_cast hn
    positivity)
  have hκ : 0≤terminalHostDegreeRadius n := by unfold terminalHostDegreeRadius; positivity
  apply regular_terminal_host_degree_recenter (terminalSampleHost n r) hB hκ hR
  intro v
  have hV : ¬terminalHostDegreeRadius n*nativeDegreeScale n <
      |degreeReal (terminalSampleHost n r) v-nativeDegreeScale n| := by
    intro hv
    have hh : terminalHostDegreeBad n r=true := (t4ClassicalBit_iff _).mpr ⟨v,hv⟩
    simp [h] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp (not_lt.mp hV)
  constructor <;> linarith only [hl,hu]

theorem terminal_host_degree_radius_small (c : ℝ) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop,terminalHostDegreeRadius n≤c := by
  have h := ((tendsto_rpow_neg_atTop terminalUniformDegreeExponent_pos).comp
    tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (show 0<c/8 by positivity))
  filter_upwards [h] with n hn
  unfold terminalHostDegreeRadius
  change (n:ℝ)^(-terminalUniformDegreeExponent)<c/8 at hn
  linarith

#print axioms terminal_host_degree_bad_small
#print axioms terminal_host_degree_gate_extract
end
end JSP960.CriticalQuery.FixedSample
