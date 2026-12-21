module

public import Response.ERLower.QRSColourInsert
public import Response.ERLower.QRSColourStrict
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section

/-! Stationarity is a one-sided directional statement. It uses strict
edge Gram, not a sign for the full star Hessian or order of channels. -/
open scoped Classical BigOperators Topology
open Finset Real Filter Set
noncomputable section
namespace Response.ERLower.QRSColour

variable {I A : Type} [Fintype I] [Fintype A]

theorem kernel_exchange (K u v : ℝ) (P Q : A → ℝ) :
    kernel K u v P Q=kernel K v u Q P := by
  unfold kernel
  have hu : base K u v=base K v u := by unfold base; ring
  have hv : dot P Q=dot Q P := by
    unfold dot
    apply sum_congr rfl
    intro a _
    ring
  rw [hu,hv]

theorem mixed_symm (K : ℝ) (c w p : I → ℝ) (P : I → A → ℝ) :
    mixedEnergy K c p P w p P=mixedEnergy K w p P c p P := by
  unfold mixedEnergy
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [kernel_exchange K (p j) (p i) (P j) (P i)]
  ring

theorem mixed_sub (K : ℝ) (h v w p : I → ℝ) (P : I → A → ℝ) :
    mixedEnergy K h p P w p P-mixedEnergy K h p P v p P =
      mixedEnergy K h p P (fun i => w i-v i) p P := by
  unfold mixedEnergy
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem edge_variation (K : ℝ) (v h p : I → ℝ) (P : I → A → ℝ) :
    HasDerivAt (fun t : ℝ => edgeEnergy K (fun i => v i+t*h i) p P)
      (2*mixedEnergy K h p P v p P) 0 := by
  have hd (i : I) : HasDerivAt (fun t : ℝ => v i+t*h i) (h i) 0 := by
    simpa only [one_mul,id_eq] using
      (((hasDerivAt_id (0:ℝ)).mul_const (h i)).const_add (v i))
  have hij (i j : I) :
      HasDerivAt (fun t : ℝ => (v i+t*h i)*(v j+t*h j)*kernel K (p i) (p j) (P i) (P j))
        ((h i*v j+v i*h j)*kernel K (p i) (p j) (P i) (P j)) 0 := by
    simpa only [zero_mul,add_zero,add_comm,Pi.mul_apply] using ((hd i).mul (hd j)).mul_const _
  have H := HasDerivAt.fun_sum (u:=(univ : Finset I)) (fun i _ =>
    HasDerivAt.fun_sum (u:=(univ : Finset I)) (fun j _ => hij i j))
  have H' :
      (∑ i,∑ j,(h i*v j+v i*h j)*kernel K (p i) (p j) (P i) (P j)) =
      mixedEnergy K h p P v p P+mixedEnergy K v p P h p P := by
    simp only [mixedEnergy,add_mul,sum_add_distrib]
  rw [H',mixed_symm K v h p P,←two_mul] at H
  exact H

theorem potential_variation (K d : ℝ) (v w p : I → ℝ) (P : I → A → ℝ)
    (J : ℝ → ℝ)
    (hJ : HasDerivAt J (d*mixedEnergy K (fun i => w i-v i) p P w p P) 0) :
    HasDerivAt (fun t => J t-d/2*edgeEnergy K (fun i => v i+t*(w i-v i)) p P)
      (d*edgeEnergy K (fun i => w i-v i) p P) 0 := by
  have h := hJ.sub ((edge_variation K v (fun i => w i-v i) p P).const_mul (d/2))
  convert h using 1
  rw [show d/2*(2*mixedEnergy K (fun i => w i-v i) p P v p P)=
    d*mixedEnergy K (fun i => w i-v i) p P v p P by ring,←mul_sub,mixed_sub]
  rfl

private theorem right_derivative_nonpos {f : ℝ → ℝ} {m : ℝ}
    (h : HasDerivAt f m 0) (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ), f t≤f 0) : m≤0 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp
    (h.hasDerivWithinAt (s:=Ioi 0))
  rw [sdiff_singleton_eq_self (by simp)] at ht
  apply le_of_tendsto ht
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [he,hmax] with t ht hm
  have hp : 0<t := ht
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hp.le

theorem stationary_on_finite_report_fibres (K d : ℝ) (v w p : I → ℝ) (P : I → A → ℝ)
    (J : ℝ → ℝ) (hK : 0<K) (hd : 0<d)
    (hbase : ∀ i j, 0≤K*p i*p j ∧ K*p i*p j<1)
    (hP : ∀ i a,0≤P i a) (hPs : ∀ i, ∑ a,P i a≤1)
    (hb : Balanced (fun i => w i-v i) p P)
    (hJ : HasDerivAt J (d*mixedEnergy K (fun i => w i-v i) p P w p P) 0)
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),
        J t-d/2*edgeEnergy K (fun i => v i+t*(w i-v i)) p P ≤ J 0-d/2*edgeEnergy K v p P) :
    ∀ i, (∑ j∈featureFibre p P i,w j) = ∑ j∈featureFibre p P i,v j := by
  have hp := potential_variation K d v w p P J hJ
  have he := right_derivative_nonpos hp (by simpa only [zero_mul,add_zero] using hmax)
  have hz : edgeEnergy K (fun i => w i-v i) p P=0 :=
    le_antisymm (nonpos_of_mul_nonpos_right he hd) (edge_energy_nonneg K _ p P hK.le hbase hP hPs hb)
  intro i
  have hh := (edge_energy_eq_zero_iff K _ p P hK hbase hP hPs hb).mp hz i
  exact sub_eq_zero.mp (by simpa only [sum_sub_distrib] using hh)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.potential_variation
#print axioms Response.ERLower.QRSColour.stationary_on_finite_report_fibres