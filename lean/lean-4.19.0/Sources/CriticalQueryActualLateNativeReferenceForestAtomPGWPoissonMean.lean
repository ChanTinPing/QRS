module

public import CriticalQueryTrueResidualForestNativeCorePlantedPoissonReference
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem native_poisson_hasSum_count (q : ℝ) :
    HasSum (fun j : ℕ=>(j:ℝ)*Poisson.mass q j) q := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, Nat.cast_zero,zero_mul,sub_zero]
  have h := (Poisson.hasSum_mass q).mul_left q
  rw [mul_one] at h
  convert h using 1
  funext j
  unfold Poisson.mass
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
  have hj : (0:ℝ)<j+1 := by positivity
  have hF : (0:ℝ)<(j.factorial:ℝ) := by positivity
  push_cast
  field_simp
  ring

theorem native_poisson_window_mean (q : ℝ) (hq : 0≤q) (m : ℕ) :
    pathMean (window q hq m) (fun c=>(decodeWindow c:ℝ))≤q := by
  unfold pathMean
  rw [Fintype.sum_option]
  change (1-∑ j : Fin m,Poisson.mass q j.val)*(m:ℝ)+
    (∑ j : Fin m,Poisson.mass q j.val*(j.val:ℝ))≤q
  rw [Fin.sum_univ_eq_sum_range]
  rw [show (∑ j : Fin m,Poisson.mass q j.val*(j.val:ℝ)) = ∑ j∈range m,Poisson.mass q j*(j:ℝ) from Fin.sum_univ_eq_sum_range (fun n=>Poisson.mass q n*(n:ℝ)) _]
  have hM := (hasSum_nat_add_iff' m).mpr (Poisson.hasSum_mass q)
  have hW := (hasSum_nat_add_iff' m).mpr (native_poisson_hasSum_count q)
  have hTail : (m:ℝ)*(1-∑ j∈range m,Poisson.mass q j)≤
      q-(∑ j∈range m,(j:ℝ)*Poisson.mass q j) := by
    have hA := hM.mul_left (m:ℝ)
    have ht : (∑' j : ℕ,(m:ℝ)*Poisson.mass q (j+m)) ≤
        ∑' j : ℕ,((j+m:ℕ):ℝ)*Poisson.mass q (j+m) := by
      exact hA.summable.tsum_le_tsum
        (fun j=>mul_le_mul_of_nonneg_right (by push_cast; linarith only [(show (0:ℝ)≤j by positivity)]) (Poisson.mass_nonneg hq _)) hW.summable
    simpa only [hA.tsum_eq,hW.tsum_eq] using ht
  simp only [mul_comm (Poisson.mass q _)] 
  linarith only [hTail]

theorem native_pgw_count_mean (W : ℕ) (q : ℝ) (hq : 0≤q) :
    pathMean (forestPlantedCountReference W q hq) (fun x=>(x.val:ℝ))≤q := by
  rw [forest_planted_exact_poisson_count_reference,pathMean_mapLaw]
  exact native_poisson_window_mean q hq (W+2)

#print axioms native_pgw_count_mean
end
end JSP960.CriticalQuery.FixedSample
