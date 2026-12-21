module

public import CriticalQuerySupercriticalPoissonThinning
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem native_poisson_tail_markov (μ : ℝ) (hμ : 0≤μ) (m : ℕ) (hm : 0<m) :
    1-(∑ j∈range m,Poisson.mass μ j)≤μ/m := by
  have hM := (hasSum_nat_add_iff' m).mpr (Poisson.hasSum_mass μ)
  have hW := (hasSum_nat_add_iff' m).mpr (native_poisson_hasSum_count μ)
  have hA := hM.mul_left (m:ℝ)
  have ht := hA.summable.tsum_le_tsum (fun j=>
      mul_le_mul_of_nonneg_right (show (m:ℝ)≤((j+m:ℕ):ℝ) by exact_mod_cast Nat.le_add_left m j)
        (Poisson.mass_nonneg hμ _)) hW.summable
  rw [hA.tsum_eq,hW.tsum_eq] at ht
  apply (le_div_iff₀ (show (0:ℝ)<m by exact_mod_cast hm)).mpr
  have hF : 0≤∑ j∈range m,(j:ℝ)*Poisson.mass μ j := by
    exact sum_nonneg (fun j _=>mul_nonneg (Nat.cast_nonneg _) (Poisson.mass_nonneg hμ _))
  nlinarith only [ht,hF]

theorem native_poisson_window_test_exact (μ : ℝ) (hμ : 0≤μ) (m : ℕ) (f : ℕ→ℝ) :
    pathMean (window μ hμ m) (fun j=>f (decodeWindow j))=
      (1-∑ j∈range m,Poisson.mass μ j)*f m+∑ j∈range m,Poisson.mass μ j*f j := by
  unfold pathMean
  rw [Fintype.sum_option]
  change (1-∑ j : Fin m,Poisson.mass μ j.val)*f m+
    (∑ j : Fin m,Poisson.mass μ j.val*f j.val)=_
  rw [Fin.sum_univ_eq_sum_range]
  rw [show (∑ j : Fin m,Poisson.mass μ j.val*f j.val)=∑ j∈range m,Poisson.mass μ j*f j from
    Fin.sum_univ_eq_sum_range (fun j=>Poisson.mass μ j*f j) m]

theorem native_poisson_window_bounded_loss
    (μ : ℝ) (hμ : 0≤μ) (m : ℕ) (hm : 0<m) (f : ℕ→ℝ)
    (hf : ∀ j,0≤f j∧f j≤1) (z : ℝ)
    (hZ : HasSum (fun j : ℕ=>Poisson.mass μ j*f j) z) :
    |pathMean (window μ hμ m) (fun j=>f (decodeWindow j))-z|≤μ/m := by
  rw [native_poisson_window_test_exact]
  let u := 1-∑ j∈range m,Poisson.mass μ j
  let v := z-∑ j∈range m,Poisson.mass μ j*f j
  have hA : HasSum (fun j : ℕ=>Poisson.mass μ (j+m)) u :=
    (hasSum_nat_add_iff' m).mpr (Poisson.hasSum_mass μ)
  have hB : HasSum (fun j : ℕ=>Poisson.mass μ (j+m)*f (j+m)) v :=
    (hasSum_nat_add_iff' m).mpr hZ
  have hu : 0≤u := by rw [←hA.tsum_eq]; exact tsum_nonneg (fun j=>Poisson.mass_nonneg hμ _)
  have hv : 0≤v := by
    rw [←hB.tsum_eq]
    exact tsum_nonneg (fun j=>mul_nonneg (Poisson.mass_nonneg hμ _) (hf _).1)
  have hVU : v≤u := by
    rw [←hA.tsum_eq,←hB.tsum_eq]
    exact hB.summable.tsum_le_tsum (fun j=>mul_le_of_le_one_right (Poisson.mass_nonneg hμ _) (hf _).2)
      hA.summable
  have hE : u*f m+(∑ j∈range m,Poisson.mass μ j*f j)-z=u*f m-v := by dsimp [v]; ring
  rw [hE]
  have hp : 0≤u*f m := mul_nonneg hu (hf _).1
  have hq : u*f m≤u := mul_le_of_le_one_right hu (hf _).2
  have hAbs : |u*f m-v|≤u := abs_le.mpr ⟨by linarith only [hp,hVU],by linarith only [hq,hv]⟩
  exact hAbs.trans (native_poisson_tail_markov μ hμ m hm)

#print axioms native_poisson_window_bounded_loss
end
end JSP960.CriticalQuery.FixedSample

