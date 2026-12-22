module

public import CriticalQueryActualLateNativeHostWindow
@[expose] public section

/-! All three actual host conditions hold on a common event in the
literal original-rank law. Their failure is not charged once per query. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival
open scoped Topology
noncomputable section

def nativeFIFOCodegreeBad (n : ℕ) (B : ℕ) (r : OriginalRank n) : Bool :=
  t4ClassicalBit (∃ x y : Fin n,(B:ℝ)<codegreeOff (terminalSampleHost n r) x y)

def nativeFIFOHostBad (n : ℕ) (B : ℕ) (z : OriginalRank n) : Bool :=
  terminalHostDegreeBad n z || (nativeFIFOSpectralBad n z || nativeFIFOCodegreeBad n B z)

def nativeFIFOCap (n : ℕ) (α : ℝ) : ℕ := ⌈(n:ℝ)^α⌉₊

theorem native_fifo_host_gate_extract {n B : ℕ} (z : OriginalRank n)
    (h : nativeFIFOHostBad n B z=false) :
    terminalHostDegreeBad n z=false ∧ nativeFIFOSpectralBad n z=false ∧
      ∀ x y : Fin n,codegreeOff (terminalSampleHost n z) x y≤(B:ℝ) := by
  have hh : terminalHostDegreeBad n z=false ∧ nativeFIFOSpectralBad n z=false ∧
      nativeFIFOCodegreeBad n B z=false := by
    simpa only [nativeFIFOHostBad,Bool.or_eq_false_iff] using h
  refine ⟨hh.1,hh.2.1,fun x y=>le_of_not_gt ?_⟩
  intro he
  have hu : nativeFIFOCodegreeBad n B z=true := (t4ClassicalBit_iff _).mpr ⟨x,y,he⟩
  simp [hh.2.2] at hu

attribute [local irreducible] physicalCompleteOffers actualRankLaw terminalSampleHost

theorem native_fifo_joint_host_gate_tendsto (α : ℝ) (hα : 0<α) :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
      (nativeFIFOHostBad n (nativeFIFOCap n α))) atTop (𝓝 0) := by
  classical
  let F (n : ℕ) := prob (actualRankLaw (physicalCompleteOffers n))
    (nativeFIFOHostBad n (nativeFIFOCap n α))
  let C := nativeFIFOSpectralC
  let β := nativeFIFOSpectralEta
  let G (n : ℕ) := 2*(n:ℝ)^(-(1:ℝ))+7*C*(n:ℝ)^(-β)+sampleHostCodegreeFailure n ((n:ℝ)^α)
  have h0 : Tendsto G atTop (𝓝 0) := by
    have hA := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
    have hB := ((tendsto_rpow_neg_atTop nativeFIFOSpectralEta_pos).comp tendsto_natCast_atTop_atTop).const_mul (7*C)
    have hC := terminal_sampleHost_codegree_polynomial_cap hα
    simpa only [G,β,mul_zero,zero_add,Pi.add_def] using! (hA.add hB).add hC
  have hNon : ∀ᶠ n in atTop,(0:ℝ)≤F n := Eventually.of_forall (fun n=>by
    unfold F prob
    apply sum_nonneg
    intro z hz
    apply mul_nonneg ((actualRankLaw (physicalCompleteOffers n)).weight_nonneg z hz)
    cases nativeFIFOHostBad n (nativeFIFOCap n α) z <;> simp [bit])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 hNon
  filter_upwards [terminal_host_degree_bad_small (1:ℝ) (by norm_num),native_fifo_spectral_bad_small] with n hD hS
  let P := actualRankLaw (physicalCompleteOffers n)
  let B := nativeFIFOCap n α
  have hC : prob P (nativeFIFOCodegreeBad n B)≤sampleHostCodegreeFailure n ((n:ℝ)^α) := by
    unfold sampleHostCodegreeFailure
    apply prob_mono_on
    intro z _ hz
    obtain ⟨x,y,hxy⟩ := (t4ClassicalBit_iff _).mp hz
    exact decide_eq_true ⟨x,y,(Nat.le_ceil _).trans_lt hxy⟩
  have hU : F n≤prob P (terminalHostDegreeBad n)+prob P (nativeFIFOSpectralBad n)+
      prob P (nativeFIFOCodegreeBad n B) := by
    change prob P (fun z=>terminalHostDegreeBad n z || (nativeFIFOSpectralBad n z || nativeFIFOCodegreeBad n B z))≤_
    have h := (finite_prob_or_bound P (terminalHostDegreeBad n) (fun z=>nativeFIFOSpectralBad n z || nativeFIFOCodegreeBad n B z)).trans
      (add_le_add_right (finite_prob_or_bound P (nativeFIFOSpectralBad n) (nativeFIFOCodegreeBad n B)) _)
    linarith
  change F n≤G n
  unfold G
  linarith only [hU,hC,hS,hD]

#print axioms native_fifo_joint_host_gate_tendsto
end
end JSP960.CriticalQuery.FixedSample
