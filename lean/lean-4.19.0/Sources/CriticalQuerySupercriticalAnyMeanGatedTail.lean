module

public import CriticalQuerySeededReferenceUngatedPGW
@[expose] public section

/-! Dropping the total-born gate for a fixed number of rows does not
require a subcritical offspring mean. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

private theorem native_gate_mean_constant {X : Type*} [Fintype X] (P : FiniteLaw X) (c : ℝ) :
    pathMean P (fun _=>c)=c := by
  unfold pathMean
  rw [←sum_mul,P.total,one_mul]

private theorem native_gate_mean_shift {X : Type*} [Fintype X] (P : FiniteLaw X) (f : X→ℝ) (c : ℝ) :
    pathMean P (fun x=>f x+c)=pathMean P f+c := by
  unfold pathMean
  simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]

theorem native_seeded_pgw_known_one_step_mean (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (IntegerAction W)) :
    pathMean (forestPlantedVisibleKernel s W μ hμ h) (fun a=>(seededReferenceKnown s W (a::h):ℝ))≤
      (seededReferenceKnown s W h:ℝ)+μ := by
  by_cases hh : forestPlantedVisibleWidth s W h=0
  · rw [forestPlantedVisibleKernel,ite_eq_left hh]
    unfold pathMean dummy
    simp [seededReferenceKnown,hμ]
  · rw [forestPlantedVisibleKernel,ite_eq_right hh,pathMean_mapLaw]
    have he : (fun a : IntegerAction W=>(seededReferenceKnown s W (a::h):ℝ)) ∘ some =
        (fun x : Fin (W+3)=>(x.val:ℝ)+(seededReferenceKnown s W h:ℝ)) := by
      funext v
      simp [seededReferenceKnown,add_comm]
    rw [he,native_gate_mean_shift]
    linarith only [native_pgw_count_mean W μ hμ]

theorem native_seeded_pgw_known_horizon_mean (s W H : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (IntegerAction W)) :
    pathMean (pathLaw (forestPlantedVisibleKernel s W μ hμ) h H)
      (fun tr=>(seededReferenceKnown s W (finalHistory H h tr):ℝ))≤
      (seededReferenceKnown s W h:ℝ)+(H:ℝ)*μ := by
  let K := forestPlantedVisibleKernel s W μ hμ
  induction H generalizing h with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact (native_gate_mean_constant (pathLaw K h 0) (seededReferenceKnown s W h:ℝ)).le
  | succ H ih =>
    erw [pathLaw,pathMean_join_exact]
    have hFirst := native_seeded_pgw_known_one_step_mean s W μ hμ h
    refine (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (ih (x::h)) ((K h).nonneg x))).trans ?_
    change pathMean (K h) (fun x=>(seededReferenceKnown s W (x::h):ℝ)+(H:ℝ)*μ)≤_
    rw [native_gate_mean_shift,Nat.cast_succ]
    linarith only [hFirst]

theorem native_seeded_gated_pgw_fixed_horizon_tv (s T W H : ℕ) (hT : 0<T) (μ : ℝ) (hμ : 0≤μ) :
    EventTVBound (pathLaw (seededReferenceGatedPgw s T W μ hμ) [] H).mass
      (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H).mass
      (((s:ℝ)+(H:ℝ)*μ)/T) := by
  let P := pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H
  let Q := pathLaw (seededReferenceGatedPgw s T W μ hμ) [] H
  let good (tr : Path (IntegerAction W) H) := seededReferenceKnown s W (finalHistory H [] tr)≤T
  have hSame : EventTVBound P.mass Q.mass (failMass P good) :=
    eventTVBound_same_on P Q good
      (fun tr ht=>(seeded_gated_pgw_mass_eq_on_completion s T W μ hμ [] H tr ht).symm)
  have hM := native_seeded_pgw_known_horizon_mean s W H μ hμ []
  have hMark : failMass P good≤
      pathMean P (fun tr=>(seededReferenceKnown s W (finalHistory H [] tr):ℝ))/T := by
    apply (le_div_iff₀ (show (0:ℝ)<T by exact_mod_cast hT)).mpr
    unfold failMass pathMean
    rw [sum_filter,sum_mul]
    apply sum_le_sum
    intro tr _
    by_cases ht : good tr
    · simp only [ht,not_true_eq_false,ite_false,zero_mul]
      exact mul_nonneg (P.nonneg _) (Nat.cast_nonneg _)
    · simp only [ht,not_false_eq_true,ite_true]
      have hTR : (T:ℝ)≤seededReferenceKnown s W (finalHistory H [] tr) := by
        have h : T≤seededReferenceKnown s W (finalHistory H [] tr) := Nat.le_of_lt (Nat.lt_of_not_ge ht)
        exact_mod_cast h
      exact mul_le_mul_of_nonneg_left hTR (P.nonneg _)
  intro u
  rw [abs_sub_comm]
  exact (hSame u).trans (hMark.trans (div_le_div_of_nonneg_right hM (Nat.cast_nonneg _)))

#print axioms native_seeded_gated_pgw_fixed_horizon_tv
end
end JSP960.CriticalQuery.FixedSample

