module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Response.Regular.OrdinaryPairBound
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {A C : Type} [Fintype A] [Fintype C]

theorem law_subsequence (p : ℕ → Probe.Law A) :
    ∃ q : Probe.Law A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a, Tendsto (fun n => (p (φ n)).w a) atTop (𝓝 (q.w a)) := by
  have evt (n : ℕ) : (p n).w ∈ Set.Icc (0 : A → ℝ) 1 :=
    ⟨(p n).nonneg,fun i => (Finset.single_le_sum (f:=(p n).w)
      (fun j _ => (p n).nonneg j) (Finset.mem_univ i)).trans_eq (p n).total⟩
  obtain ⟨w,iv,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq evt
  have z (i) : Tendsto (fun n => (p (φ n)).w i) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp h i
  have u : (∑ i, w i) = 1 := by
    have r := tendsto_finsetSum Finset.univ (fun i _ => z i)
    simp only [Probe.Law.total] at r
    exact tendsto_nhds_unique r tendsto_const_nhds
  exact ⟨⟨w,iv.1,u⟩,φ,hφ,z⟩

theorem legal_limit {p : ℕ → Probe.Law (C × C)} {q : Probe.Law (C × C)}
    (h : ∀ a, Tendsto (fun n => (p n).w a) atTop (𝓝 (q.w a))) (a : C × C) :
    Tendsto (fun n => legalMass (p n) a) atTop (𝓝 (legalMass q a)) :=
  ((tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ (fun i _ => h (a.1,i)))).sub
    (tendsto_finsetSum Finset.univ (fun i _ => h (i,a.2)))).add (h a)

theorem pair_rate_limit {p : ℕ → Probe.Law (C × C)} {q : Probe.Law (C × C)}
    (h : ∀ a, Tendsto (fun n => (p n).w a) atTop (𝓝 (q.w a)))
    (pos : ∀ a, 0 < legalMass q a) (d : ℝ) :
    Tendsto (fun n => colourExponent d (p n)) atTop (𝓝 (colourExponent d q)) := by
  unfold colourExponent entropy Probe.avg
  apply Tendsto.add
  · apply Tendsto.neg
    refine tendsto_finsetSum _ fun a _ => ?_
    exact (continuous_mul_log.tendsto _).comp (h a)
  · apply Tendsto.const_mul
    exact tendsto_finsetSum _ fun i _ => (h i).mul ((legal_limit h i).log (pos i).ne')

end Response.Regular
