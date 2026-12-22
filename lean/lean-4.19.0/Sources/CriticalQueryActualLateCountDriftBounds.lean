module

public import CriticalQueryActualLateCountMGF
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem literal_reference_mean_increment_from_support (W C r : ℕ) (p : ℝ)
    (hp : 0<p) (hp1 : p<1) (h : List (IntegerAction W)) :
    literalReferenceMeanIncrement W C r p hp hp1 h =
      if (ordinalFromCounts h).queue=[] then 0 else
        liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)-1 := by
  classical
  let Q : FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h
  change pathMean Q ordinalIntegerIncrement=_
  by_cases hQ : (ordinalFromCounts h).queue=[]
  · rw [ite_eq_left hQ]
    unfold pathMean
    apply sum_eq_zero
    intro a _
    by_cases ha : 0<Q.mass a
    · have hS := literal_reference_support_good r C p hp hp1 h a ha
      cases a with
      | none => simp [ordinalIntegerIncrement]
      | some k => exact (hS.1 hQ).elim
    · rw [le_antisymm (le_of_not_gt ha) (Q.nonneg a),zero_mul]
  · rw [ite_eq_right hQ]
    change pathMean Q ordinalIntegerIncrement=pathMean Q (fun a=>(eventTagCount a:ℝ))-1
    unfold pathMean
    calc
      _ = ∑ a,Q.mass a*((eventTagCount a:ℝ)-1) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : 0<Q.mass a
        · have hS := literal_reference_support_good r C p hp hp1 h a ha
          cases a with
          | none => exact (hQ hS).elim
          | some k => rfl
        · rw [le_antisymm (le_of_not_gt ha) (Q.nonneg a),zero_mul,zero_mul]
      _ = _ := by simp only [mul_sub,sum_sub_distrib,mul_one,Q.total]

theorem literal_reference_truncation_scalar_uniform (r u C : ℕ) (p t : ℝ)
    (hp : 0≤p) (ht : 0≤t) (hu : u≤r) :
    (u:ℝ)*Real.exp ((u:ℝ)*p*(Real.exp t-1)-t*C)≤
      (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C) := by
  apply mul_le_mul (by exact_mod_cast hu) _ (Real.exp_pos _).le (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have hE : 0≤Real.exp t-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ht)
  have hur : (u:ℝ)≤(r:ℝ) := by exact_mod_cast hu
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hur hp) hE) _

def literalReferenceUpperPotential (M : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  ((min j M:ℕ):ℝ)*δ

theorem literal_reference_step_mean_bounds (W C r K M : ℕ) (p : ℝ)
    (hp : 0<p) (hp1 : p<1) (h : List (IntegerAction W)) (a : IntegerAction W)
    (hA : ordinalCountActionGood (ordinalFromCounts h) C a)
    (hLen : h.length≤K) (hW : C≤W+2)
    (hCap : ∀ k,some k∈h→k.val≤C)
    (hKnown : (ordinalFromCounts h).known≤r)
    (hSuffix : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h))
    (δ t : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) :
    let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C);
    -(δ+(K*(C+1):ℕ)*p+E)≤literalReferenceMeanIncrement W C r p hp hp1 h ∧
      literalReferenceMeanIncrement W C r p hp hp1 h≤
        literalReferenceUpperPotential M δ (ordinalPopCount (a::h))-
          literalReferenceUpperPotential M δ (ordinalPopCount h)+E := by
  let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
  have hE : 0≤E := by dsimp [E]; positivity
  dsimp only
  rw [literal_reference_mean_increment_from_support]
  cases a with
  | none =>
    rw [ite_eq_left (show (ordinalFromCounts h).queue=[] from hA)]
    simp only [ordinalPopCount,sub_self,zero_add]
    refine ⟨?_,hE⟩
    change -(δ+((K*(C+1):ℕ):ℝ)*p+E)≤0
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (K*(C+1))) hp.le]
  | some k =>
    rw [ite_eq_right hA.1]
    let I := (ordinalFromCounts h).known
    let Q := cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h
    have hB := (literal_reference_nonroot_mean W C r p hp hp1 h hA.1 hW t ht).trans
      (literal_reference_truncation_scalar_uniform r (r-I) C p t hp.le ht (Nat.sub_le _ _))
    change |liftedPrescribedCountMean Q-((r-I:ℕ):ℝ)*p|≤E at hB
    have hKnown' : I≤r := hKnown
    rw [Nat.cast_sub hKnown'] at hB
    change -(δ+((K*(C+1):ℕ):ℝ)*p+E)≤liftedPrescribedCountMean Q-1 ∧
      liftedPrescribedCountMean Q-1≤literalReferenceUpperPotential M δ (ordinalPopCount (some k::h))-
        literalReferenceUpperPotential M δ (ordinalPopCount h)+E
    have hI := (ordinal_known_at_most_count_cap C h hCap).trans (Nat.mul_le_mul_right (C+1) hLen)
    have hIle : (I:ℝ)≤((K*(C+1):ℕ):ℝ) := by exact_mod_cast hI
    have hPop : (ordinalPopCount h:ℝ)≤(I:ℝ) := by exact_mod_cast hSuffix.1
    have hB' := abs_le.mp hB
    have hCrit' := abs_le.mp hCrit
    refine ⟨?_,?_⟩
    · linarith only [hB'.1,hCrit'.1,mul_le_mul_of_nonneg_right hIle hp.le]
    · simp only [ordinalPopCount,literalReferenceUpperPotential]
      by_cases hj : ordinalPopCount h<M
      · rw [min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj)]
        push_cast
        linarith only [hB'.2,hCrit'.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) I) hp.le]
      · have hmj : M≤ordinalPopCount h := le_of_not_gt hj
        have hc : (M:ℝ)≤(ordinalPopCount h:ℝ) := by exact_mod_cast hmj
        have hProd := mul_le_mul_of_nonneg_right (hc.trans hPop) hp.le
        rw [min_eq_right hmj,min_eq_right (by omega)]
        linarith only [hB'.2,hCrit'.2,hM,hProd]

#print axioms literal_reference_step_mean_bounds
end
end JSP960.CriticalQuery.FixedSample
