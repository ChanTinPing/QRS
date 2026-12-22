module

public import CriticalQueryTrueResidualForestTerminalSpectralMean
public import CriticalQueryTrueResidualForestSpectralHoles
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def forestTerminalHoleBeta : ℝ := t4SingleRateExponent/2
def forestTerminalHoleConstant : ℝ := max (t4SingleRateC+1) forestSixTraceRateConstant

theorem forest_terminal_hole_beta_pos : 0<forestTerminalHoleBeta := by
  norm_num [forestTerminalHoleBeta,t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM]

/-- Original deletion rank law: with a polynomially small exception,
every large hole simultaneously has the compressed spectral bound and
a minimum-degree core. Applies to adaptively selected holes. -/
theorem forest_terminal_all_large_holes_power :
    ∀ᶠ n : ℕ in atTop,
      let D := actualRankLaw (physicalCompleteOffers n)
      let d := (n:ℝ)*t4Nominal n
      let s := (n:ℝ)^(-forestTerminalHoleBeta/3)
      let Q := fun i=>(forestActualMeanDegree univ (terminalSampleHost n i))/(n:ℝ)
      (∑ i∈D.outcomes,if ¬(∀ H : Finset (Fin n), 8≤H.card → n≤2*H.card →
        (∀ f : Fin n→ℝ,forestSq H
          (forestKernelApply H (fun x y=>forestAdjMatrix (terminalSampleHost n i) x y-Q i) f)≤
          (13*d^2*s)*forestSq H f) ∧
        ∃ K⊆H,(∀ x∈K,d/8≤forestHostDegree K (forestAdjMatrix (terminalSampleHost n i)) x) ∧
          ((H\K).card:ℝ)≤3328*(H.card:ℝ)*s) then D.weight i else 0)≤
        7*forestTerminalHoleConstant*(n:ℝ)^(-forestTerminalHoleBeta) := by
  classical
  let β := forestTerminalHoleBeta
  let C := forestTerminalHoleConstant
  have hβ : 0<β := forest_terminal_hole_beta_pos
  have hβ' : t4SingleRateExponent≤forestT4RateExponent := by
    norm_num [t4SingleRateExponent,t4FixedRateA,forestT4RateExponent,canonicalBFLGamma,canonicalBFLM]
  have hC : 0≤C := (add_nonneg (Real.sqrt_nonneg _) zero_le_one).trans (le_max_left (t4SingleRateC+1) forestSixTraceRateConstant)
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA := (tendsto_rpow_neg_atTop hβ).comp hCast
  have hS := (tendsto_rpow_neg_atTop (show 0<β/3 by linarith)).comp hCast
  filter_upwards [forest_terminal_mean_degree_lower_power,forest_terminal_sample_host_six_power_mean,
    hA.eventually (Iio_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    hS.eventually (Iio_mem_nhds (show (0:ℝ)<1/26624 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hm ht hA hS hn
  let D := actualRankLaw (physicalCompleteOffers n)
  let d := (n:ℝ)*t4Nominal n
  let a := (n:ℝ)^(-β)
  let u := C*(n:ℝ)^(-t4SingleRateExponent)
  let s := (n:ℝ)^(-β/3)
  let Q := fun i=>(forestActualMeanDegree univ (terminalSampleHost n i))/(n:ℝ)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hd : 0<d := mul_pos hn0 (forest_t4_nominal_pos n (by omega))
  have hN : 0<((univ:Finset (Fin n)).card:ℝ) := by rwa [card_univ,Fintype.card_fin]
  have ha : 0<a := Real.rpow_pos_of_pos hn0 _
  have ha1 : a≤1/16 := le_of_lt hA
  have hs : a^(1/3:ℝ)=s := by unfold a s; rw [←Real.rpow_mul hn0.le]; congr 1; ring
  have hs1 : a^(1/3:ℝ)≤1/26624 := by
    rw [hs]
    change (n:ℝ)^(-(β/3))<1/26624 at hS
    unfold s
    rw [show -β/3=-(β/3) by ring]
    exact le_of_lt hS
  have hh : forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)≤u := by
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) hC)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh 1) (pow_nonneg hd.le _))
  have hμ : d*(1-u)≤forestTerminalDegreeMean n := by
    apply le_trans _ hm
    have hL := mul_le_mul_of_nonneg_right (le_max_left (t4SingleRateC+1) forestSixTraceRateConstant)
      (show 0≤(n:ℝ)^(-t4SingleRateExponent) by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hL 1) hd.le
  have h := forest_trace_control_fail_mass D.outcomes D.weight (terminalSampleHost n) univ
    d u a hd ha ha1 hN D.weight_nonneg D.total hμ ht'
  have he : 7*u/a=7*C*(n:ℝ)^(-β) := by
    unfold u a
    rw [div_eq_mul_inv,←Real.rpow_neg hn0.le,neg_neg]
    calc
      _ = 7*C*((n:ℝ)^(-t4SingleRateExponent)*(n:ℝ)^β) := by ring
      _ = _ := by rw [←Real.rpow_add hn0]; unfold β forestTerminalHoleBeta; congr 2; ring
  rw [he] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  by_cases hg : forestTraceControl univ (terminalSampleHost n i) d a
  · have hShape (H : Finset (Fin n)) (h8 : 8≤H.card) (hHalf : n≤2*H.card) :
      (∀ f : Fin n→ℝ,forestSq H
        (forestKernelApply H (fun x y=>forestAdjMatrix (terminalSampleHost n i) x y-Q i) f)≤
        (13*d^2*s)*forestSq H f) ∧
      ∃ K⊆H,(∀ x∈K,d/8≤forestHostDegree K (forestAdjMatrix (terminalSampleHost n i)) x) ∧
        ((H\K).card:ℝ)≤3328*(H.card:ℝ)*s := by
      have hH : (univ:Finset (Fin n)).card≤2*H.card := by simpa using hHalf
      have hHole := forest_trace_control_all_large_holes univ H (terminalSampleHost n i)
        (subset_univ H) h8 hH d a hd ha ha1 hs1 hg
      dsimp only at hHole
      rw [hs] at hHole
      simpa only [card_univ,Fintype.card_fin,Q] using hHole
    rw [ite_eq_right (not_not_intro hShape),ite_eq_right (not_not_intro hg)]
  · rw [ite_eq_left hg]
    split_ifs
    · exact D.weight_nonneg i hi
    · exact le_rfl
end
end JSP960.CriticalQuery.FixedSample
