module

public import CriticalQueryTrueResidualForestTerminalSpectralNoPointwise
public import CriticalQueryTrueResidualForestTraceControl
public import BookPrivateCavitySameMStaticPositiveT4MomentRate
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section
theorem forest_terminal_mean_degree_lower_power :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*t4Nominal n*(1-(t4SingleRateC+1)*(n:ℝ)^(-t4SingleRateExponent))≤forestTerminalDegreeMean n := by
  classical
  filter_upwards [t4_original_single_positive_power,eventually_ge_atTop (1:ℕ)] with n hT hn
  let s := (n:ℝ)^(-t4SingleRateExponent)
  let u := (t4SingleRateC+1)*s
  have hs : 0≤s := by positivity
  have hC : 0≤t4SingleRateC := Real.sqrt_nonneg _
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hη : t4SingleRateExponent≤1 := by norm_num [t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM]
  have hU : 1≤(n:ℝ)*s := by
    unfold s
    calc
      1 ≤ (n:ℝ)^(1-t4SingleRateExponent) := Real.one_le_rpow hn1 (by linarith)
      _ = _ := by
        rw [sub_eq_add_neg,Real.rpow_add (zero_lt_one.trans_le hn1),Real.rpow_one]
  let q := t4Nominal n
  let D := actualRankLaw (physicalCompleteOffers n)
  let M := fun x y : Fin n=>forestExpect D.outcomes D.weight
    (fun r=>forestAdjMatrix (terminalSampleHost n r) x y)
  have hq : 0<q := forest_t4_nominal_pos n (by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hTerm (x y : Fin n) (hxy : x≠y) : q*(1-t4SingleRateC*s)≤M x y := by
    unfold M
    rw [forest_terminal_adj_expect_singleton n x y hxy]
    have h := hT x.val y.val x.isLt y.isLt (fun h=>hxy (Fin.ext h))
    rw [mul_comm]
    apply (le_div_iff₀ hq).mp
    linarith only [(abs_le.mp h).1]
  have hDiag (x : Fin n) : M x x=0 := by simp [M,forestExpect,forestAdjMatrix,SimpleGraph.loopless]
  have hA (x : Fin n) : ((n-1:ℕ):ℝ)*(q*(1-t4SingleRateC*s))≤∑ y,M x y := by
    rw [←sum_erase_add _ _ (mem_univ x),hDiag x,add_zero]
    have h := sum_le_sum (s:=(univ:Finset (Fin n)).erase x)
      (fun y hy=>hTerm x y (mem_erase.mp hy).1.symm)
    rwa [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at h
  have hSum : (n:ℝ)*(((n-1:ℕ):ℝ)*(q*(1-t4SingleRateC*s)))≤∑ x,∑ y,M x y := by
    have h := sum_le_sum (s:=(univ:Finset (Fin n))) (fun x _=>hA x)
    rwa [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  have hForm : forestTerminalDegreeMean n=(∑ x,∑ y,M x y)/(n:ℝ) := by
    unfold forestTerminalDegreeMean forestExpect forestActualMeanDegree forestUniformMean forestHostDegree M
    simp only [card_univ,Fintype.card_fin]
    change (∑ r∈D.outcomes,D.weight r*((∑ x : Fin n,∑ y : Fin n,
      forestAdjMatrix (terminalSampleHost n r) x y)/(n:ℝ)))=
      (∑ x : Fin n,∑ y : Fin n,∑ r∈D.outcomes,D.weight r*forestAdjMatrix (terminalSampleHost n r) x y)/(n:ℝ)
    simp_rw [←mul_div_assoc]
    rw [←sum_div]
    simp only [mul_sum]
    congr 1
    calc
      _ = ∑ x : Fin n,∑ r∈D.outcomes,∑ y : Fin n,D.weight r*forestAdjMatrix (terminalSampleHost n r) x y := sum_comm
      _ = _ := sum_congr rfl (fun x _=>sum_comm)
  rw [hForm]
  have heL : (n:ℝ)*(1-u)≤((n-1:ℕ):ℝ)*(1-t4SingleRateC*s) := by
    rw [Nat.cast_sub hn,Nat.cast_one]
    unfold u
    nlinarith only [hU,mul_nonneg hC hs]
  have he := mul_le_mul_of_nonneg_left heL hq.le
  have hLow : (n:ℝ)*q*(1-u)≤((n-1:ℕ):ℝ)*(q*(1-t4SingleRateC*s)) := by
    convert he using 1 <;> ring
  exact hLow.trans ((le_div_iff₀ hn').mpr (by
    rw [mul_comm _ (n:ℝ)]
    exact hSum))

end
end JSP960.CriticalQuery.FixedSample