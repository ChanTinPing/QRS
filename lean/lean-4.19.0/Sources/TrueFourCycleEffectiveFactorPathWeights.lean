module

public import TrueFourCycleEffectiveSharedFactorFixedEnds
public import TrueFourCycleEffectiveUnrestrictedMeetingSum
public import TrueFourCycleEffectiveMarkMeasurable
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset Matrix
open scoped BigOperators
noncomputable section

def effectiveLabelPathLifetimes {I : Type*} {L : ℕ}
    (P : Fin (L+1)→I) (m : I→Measure ℝ) (r : I→I→Measure ℝ) :
    EffectivePathLifeKey L→Measure ℝ
  | .inl i => m (P i)
  | .inr i => r (P i.castSucc) (P i.succ)

instance effective_label_path_lifetimes_probability {I : Type*} {L : ℕ}
    (P : Fin (L+1)→I) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ v,IsProbabilityMeasure (m v)] [∀ u v,IsProbabilityMeasure (r u v)]
    (i : EffectivePathLifeKey L) :
    IsProbabilityMeasure (effectiveLabelPathLifetimes P m r i) := by
  cases i with
  | inl i => exact inferInstanceAs (IsProbabilityMeasure (m (P i)))
  | inr i => exact inferInstanceAs (IsProbabilityMeasure (r (P i.castSucc) (P i.succ)))

def effectiveLifetimeTransition {I : Type*}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) (a : ℝ) : Matrix I I ℝ := fun u v =>
  offLifetimeTail (m v) a * offLifetimeTail (r u v) a

def effectiveLifetimeCentral {I : Type*} (r : I→I→Measure ℝ) (a : ℝ) :
    Matrix I I ℝ := fun u v=>offLifetimeTail (r u v) a

theorem effective_factor_left_steps {I : Type*} {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) :
    let P := effectiveFactorAssemble j u v x y
    effectiveLeftRimWeight j (effectiveLabelPathLifetimes P m r) =
      effectiveWalkStep (effectiveLifetimeTransition m r) u x := by
  dsimp only
  funext i z
  let p := effectiveFactorAssemble j u v x y
  let k := i.castLE j.isLt.le
  have hHead : k.succ = effectiveFactorVertexEquiv j (.inl i.succ) := rfl
  have hPrev : k.castSucc = effectiveFactorVertexEquiv j (.inl i.castSucc) := rfl
  change offLifetimeTail (m (p k.succ)) z *
      offLifetimeTail (r (p k.castSucc) (p k.succ)) z = _
  dsimp only [p]
  simp only [hHead,hPrev,effective_factor_assemble_left]
  rfl

theorem effective_factor_right_steps {I : Type*} {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I)
    (hSym : ∀ i k,r i k=r k i) :
    let P := effectiveFactorAssemble j u v x y
    effectiveRightRimWeight j (effectiveLabelPathLifetimes P m r) =
      effectiveWalkStep (effectiveLifetimeTransition m r) v y := by
  dsimp only
  funext i z
  let p := effectiveFactorAssemble j u v x y
  let k := i.castLE j.rev.isLt.le
  have hHead : k.succ.rev = effectiveFactorVertexEquiv j (.inr i.succ) := rfl
  have hPrev : k.castSucc.rev = effectiveFactorVertexEquiv j (.inr i.castSucc) := rfl
  have h1 : k.rev.succ=k.castSucc.rev := by
    apply Fin.ext
    change L-(k.val+1)+1=(L+1)-(k.val+1)
    have h := k.isLt
    omega
  have h2 : k.rev.castSucc=k.succ.rev := by
    apply Fin.ext
    change k.rev.val=k.succ.rev.val
    rw [Fin.val_rev,Fin.val_rev]
    change L-(k.val+1)=L+1-(k.val+1+1)
    omega
  change offLifetimeTail (m (p k.succ.rev)) z *
      offLifetimeTail (r (p k.rev.castSucc) (p k.rev.succ)) z = _
  dsimp only [p]
  simp only [h1,h2,hHead,hPrev,effective_factor_assemble_right]
  rw [hSym (effectiveConsVertex v y i.succ) (effectiveConsVertex v y i.castSucc)]
  rfl

theorem effective_cons_last_target {I : Type*} {k : ℕ} (u : I) (x : Fin k→I) :
    effectiveConsVertex u x (Fin.last k)=effectiveWalkTarget u x := by
  cases k <;> rfl

theorem effective_factor_center_lifetime {I : Type*} {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    (u v : I) (x : Fin j.val→I) (y : Fin j.rev.val→I) :
    let P := effectiveFactorAssemble j u v x y
    effectiveLabelPathLifetimes P m r (.inr j) =
      r (effectiveWalkTarget u x) (effectiveWalkTarget v y) := by
  dsimp only
  simp only [effectiveLabelPathLifetimes]
  rw [←effective_factor_vertices_left_last j,←effective_factor_vertices_right_last j,
    effective_factor_assemble_left,effective_factor_assemble_right,
    effective_cons_last_target,effective_cons_last_target]

theorem effective_lifetime_tail_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0≤offLifetimeTail μ t ∧ offLifetimeTail μ t≤1 := by
  unfold offLifetimeTail
  refine ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top ?_).trans_eq ENNReal.toReal_one⟩
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ : μ univ=1)

theorem effective_lifetime_walk_weight_measurable {I : Type*}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ v,IsProbabilityMeasure (m v)] [∀ u v,IsProbabilityMeasure (r u v)]
    {k : ℕ} (u : I) (x : Fin k→I) (i : Fin k) :
    Measurable (effectiveWalkStep (effectiveLifetimeTransition m r) u x i) :=
  (effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _)

theorem effective_lifetime_walk_weight_abs {I : Type*}
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ v,IsProbabilityMeasure (m v)] [∀ u v,IsProbabilityMeasure (r u v)]
    {k : ℕ} (u : I) (x : Fin k→I) (i : Fin k) (z : ℝ) :
    |effectiveWalkStep (effectiveLifetimeTransition m r) u x i z|≤1 := by
  change |offLifetimeTail (m (x i)) z * offLifetimeTail (r _ (x i)) z|≤1
  rw [abs_mul]
  have H (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      |offLifetimeTail μ z|≤1 :=
    (abs_of_nonneg (effective_lifetime_tail_bounds μ z).1).trans_le (effective_lifetime_tail_bounds μ z).2
  exact (mul_le_mul (H _) (H _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

#print axioms effective_factor_left_steps
#print axioms effective_factor_right_steps
#print axioms effective_factor_center_lifetime
end
end JSP960.TrueFourCycle
