module

public import CriticalQueryTrueResidualForestNativeSixFin
public import CriticalQueryTrueResidualForestSpectralProbability
public import BookPrivateCavitySameMStaticPositiveT4Single
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def forestTerminalDegreeMean (n : ℕ) : ℝ :=
  let D := actualRankLaw (physicalCompleteOffers n)
  forestExpect D.outcomes D.weight (fun r=>forestActualMeanDegree univ (terminalSampleHost n r))

theorem forest_terminal_adj_expect_singleton (n : ℕ) (x y : Fin n) (hxy : x≠y) :
    let D := actualRankLaw (physicalCompleteOffers n)
    forestExpect D.outcomes D.weight (fun r=>forestAdjMatrix (terminalSampleHost n r) x y)=
      t4OriginalPositive n {edge x.val y.val} := by
  classical
  dsimp only
  unfold forestExpect t4OriginalPositive prob
  apply sum_congr rfl
  intro r _
  dsimp only
  rw [forest_terminal_adjacency_fin_nat]
  have hne : x.val≠y.val := fun h=>hxy (Fin.ext h)
  unfold forestAdjMatrix forestNativeGraph t4SeedHit bit
  simp [hne]

theorem forest_terminal_mean_degree_lower_relative (u : ℝ) (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*t4Nominal n*(1-u)≤forestTerminalDegreeMean n := by
  classical
  have ht4 := t4_original_single_positive (u/2) (by positivity)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/u)
  filter_upwards [ht4,ht,eventually_ge_atTop (1:ℕ)] with n hT hN hn
  let q := t4Nominal n
  let D := actualRankLaw (physicalCompleteOffers n)
  let M := fun x y : Fin n=>forestExpect D.outcomes D.weight
    (fun r=>forestAdjMatrix (terminalSampleHost n r) x y)
  have hq : 0<q := forest_t4_nominal_pos n (by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hU : (2:ℝ)≤(n:ℝ)*u := (div_le_iff₀ hu).mp hN
  have hTerm (x y : Fin n) (hxy : x≠y) : q*(1-u/2)≤M x y := by
    unfold M
    rw [forest_terminal_adj_expect_singleton n x y hxy]
    have h := hT x.val y.val x.isLt y.isLt (fun h=>hxy (Fin.ext h))
    rw [mul_comm]
    apply (le_div_iff₀ hq).mp
    linarith only [(abs_lt.mp h).1]
  have hDiag (x : Fin n) : M x x=0 := by simp [M,forestExpect,forestAdjMatrix,SimpleGraph.loopless]
  have hA (x : Fin n) : ((n-1:ℕ):ℝ)*(q*(1-u/2))≤∑ y,M x y := by
    rw [←sum_erase_add _ _ (mem_univ x),hDiag x,add_zero]
    have h := sum_le_sum (s:=(univ:Finset (Fin n)).erase x)
      (fun y hy=>hTerm x y (mem_erase.mp hy).1.symm)
    rwa [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at h
  have hSum : (n:ℝ)*(((n-1:ℕ):ℝ)*(q*(1-u/2)))≤∑ x,∑ y,M x y := by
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
  have heL : (n:ℝ)*(1-u)≤((n-1:ℕ):ℝ)*(1-u/2) := by
    rw [Nat.cast_sub hn,Nat.cast_one]
    nlinarith only [hu,hU]
  have he := mul_le_mul_of_nonneg_left heL hq.le
  have hLow : (n:ℝ)*q*(1-u)≤((n-1:ℕ):ℝ)*(q*(1-u/2)) := by
    convert he using 1 <;> ring
  exact hLow.trans ((le_div_iff₀ hn').mpr (by
    rw [mul_comm _ (n:ℝ)]
    exact hSum))

/-- Both moments refer to the original physical priority law, so the
remaining event is only the actual uniform relative degree corridor. -/
theorem forest_terminal_sample_spectral_moment_transfer
    (u a : ℝ) (hu : 0<u) (hu1 : u≤1) (ha : 0<a) (ha1 : a≤1) :
    ∀ᶠ n : ℕ in atTop,
      let D := actualRankLaw (physicalCompleteOffers n)
      let d := (n:ℝ)*t4Nominal n
      (∑ i∈D.outcomes,if ¬forestSpectralOpOK univ (terminalSampleHost n i)
        (26*d^2*a^(1/3:ℝ)) then D.weight i else 0)≤
      (∑ i∈D.outcomes,if ¬forestDegreeAtMeanOK univ (terminalSampleHost n i) d a
        then D.weight i else 0)+7*u/a := by
  classical
  filter_upwards [forest_terminal_mean_degree_lower_relative u hu,
    forest_terminal_sample_host_six_mean u hu,eventually_ge_atTop (1:ℕ)] with n hm ht hn
  let D := actualRankLaw (physicalCompleteOffers n)
  have hd : 0<(n:ℝ)*t4Nominal n :=
    mul_pos (by exact_mod_cast (show 0<n by omega)) (forest_t4_nominal_pos n (by omega))
  have hN : 0<((univ:Finset (Fin n)).card:ℝ) := by
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast (show 0<n by omega)
  exact forest_spectral_fail_mass D.outcomes D.weight (terminalSampleHost n) univ
    ((n:ℝ)*t4Nominal n) u a hd hu1 ha ha1 hN D.weight_nonneg D.total hm ht

end
end JSP960.CriticalQuery.FixedSample

