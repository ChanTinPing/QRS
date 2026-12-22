module

public import CriticalQueryActualLiteralReferenceSchedule
public import CriticalQueryBoundedIidMean
public import CriticalQueryActualOrdinalSuffix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem literal_reference_nonroot_mean (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W)) (hQ : (ordinalFromCounts h).queue≠[])
    (hW : C≤W+2) (t : ℝ) (ht : 0≤t) :
    let u := r-(ordinalFromCounts h).known
    |liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)-
        (u:ℝ)*p|≤(u:ℝ)*Real.exp ((u:ℝ)*p*(Real.exp t-1)-t*C) := by
  simp only [literalReferenceRemaining,ite_eq_right hQ,cappedIntegerReference]
  exact bounded_iid_births_mean_near_raw p hp.le hp1.le _ W C hW t ht _

theorem literal_reference_ordinal_nominal_drift (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W))
    (hQ : (ordinalFromCounts h).queue≠[])
    (hKnown : (ordinalFromCounts h).known≤r)
    (hSuffix : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h))
    (hW : C≤W+2) (t : ℝ) (ht : 0≤t) :
    let u := r-(ordinalFromCounts h).known
    let ell := (ordinalFromCounts h).queue.length
    |(liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)-1)
      -((r:ℝ)*p-1-(ordinalPopCount h:ℝ)*p-(ell:ℝ)*p)|≤
      (u:ℝ)*Real.exp ((u:ℝ)*p*(Real.exp t-1)-t*C) := by
  have hKnownFold : (ordinalFromCounts h).known=ordinalPopCount h+(ordinalFromCounts h).queue.length := by
    rw [hSuffix.2,List.length_range']
    have hh := hSuffix.1
    omega
  have he : (((r-(ordinalFromCounts h).known:ℕ):ℝ)*p)=
      (r:ℝ)*p-(ordinalPopCount h:ℝ)*p-((ordinalFromCounts h).queue.length:ℝ)*p := by
    rw [Nat.cast_sub hKnown]
    have hh := congrArg (fun n : ℕ=>(n:ℝ)) hKnownFold
    push_cast at hh
    linarith only [congrArg (fun x : ℝ=>x*p) hh]
  have H := literal_reference_nonroot_mean W C r p hp hp1 h hQ hW t ht
  dsimp only at H ⊢
  have hLeft :
      (liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)-1)
          -((r:ℝ)*p-1-(ordinalPopCount h:ℝ)*p-((ordinalFromCounts h).queue.length:ℝ)*p)=
      liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)
          -(((r-(ordinalFromCounts h).known:ℕ):ℝ)*p) := by rw [he]; ring
  rw [hLeft]
  exact H

theorem late_positive_drift_interval (p δ : ℝ) (M i j : ℕ) (hp : 0≤p) (hδ : 0≤δ)
    (hM : δ≤(M:ℝ)*p) :
    (∑ k∈Ico i j, (δ-(k:ℝ)*p))≤(M:ℝ)*δ := by
  let P := (Ico i j).filter (fun k=>k<M)
  have ht : ∀ k∈Ico i j,δ-(k:ℝ)*p≤(if k < M then δ else 0) := by
    intro k _
    by_cases hk : k<M
    · rw [ite_eq_left hk]
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp]
    · rw [ite_eq_right hk]
      have hLe : (M:ℝ)≤k := by exact_mod_cast Nat.le_of_not_gt hk
      linarith [mul_le_mul_of_nonneg_right hLe hp]
  have hCard : P.card≤M := by
    have H := card_le_card (show P⊆range M from fun k hk=>mem_range.mpr (mem_filter.mp hk).2)
    rwa [card_range] at H
  apply (sum_le_sum ht).trans
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hδ

#print axioms literal_reference_ordinal_nominal_drift
#print axioms late_positive_drift_interval
end
end JSP960.CriticalQuery.FixedSample
