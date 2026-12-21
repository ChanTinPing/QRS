module

public import TrueFourCycleDirectNativeDirtyPrefix
public import TrueFourCycleDirectProductGlue
public import TrueFourCycleNonincidentLiteralTimeIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section

/-- A single replica is an exact standard-Borel reindexing, not a
marginalization of a larger tape. Applies to ALL events, in particular
the witnessed native dirty existential without any measurability debt. -/
theorem direct_single_replica_measure {I : Type*} [Fintype I] (A : Set (I→ℝ)) :
    (PriorityClockLaw.clockMeasure clockMeasure)
      {x : I×Fin 1→ℝ | (fun u=>x (u,0))∈A} =
    (PriorityClockLaw.clockMeasure clockMeasure) A := by
  let j : I↪I×Fin 1 := ⟨fun u=>(u,0),fun a b h=>congrArg Prod.fst h⟩
  let f : (I×Fin 1→ℝ)→(I→ℝ) := fun x u=>x (j u)
  let r : (I→ℝ)→(I×Fin 1→ℝ) := fun x u=>x u.1
  have hf := clock_marginal_embedding clockMeasure j
  have he : Function.Bijective f := by
    constructor
    · intro x y h
      funext u
      have h0 : u.2=0 := Subsingleton.elim _ _
      have heq : u=(u.1,0) := Prod.ext rfl h0
      rw [heq]
      exact congrFun h u.1
    · intro x
      exact ⟨r x,rfl⟩
  let e : (I×Fin 1→ℝ)≃(I→ℝ) :=
    ⟨f,r,fun x=>he.1 (show f (r (f x))=f x from rfl),fun _=>rfl⟩
  have hR : Measurable r := measurable_pi_lambda _ (fun u=>measurable_pi_apply u.1)
  let E : (I×Fin 1→ℝ)≃ᵐ(I→ℝ) := ⟨e,hf.measurable,hR⟩
  change (PriorityClockLaw.clockMeasure clockMeasure) (E ⁻¹' A) = _
  rw [← E.measurableEmbedding.map_apply _ A]
  change (Measure.map f (PriorityClockLaw.clockMeasure clockMeasure)) A = _
  rw [hf.map_eq]

/-- With the exact observed six-edge seed, the clean term pays the
fixed-seed prefix support probability once; dirty and raw tails can
then be inserted with their separate true annealed bounds. -/
theorem direct_seed_stopped_average {H : Type*} (Q : OutcomeLaw H)
    (ok : H→Bool) (M dirt raw : H→ℝ) (C q ID R : ℝ)
    (hC : 0≤C) (hP : prob Q ok≤q)
    (hM : ∀ h∈Q.outcomes,ok h=true→M h≤C+dirt h+raw h)
    (hD : (∑ h∈Q.outcomes,Q.weight h*(if ok h then dirt h else 0))≤ID)
    (hR : (∑ h∈Q.outcomes,Q.weight h*(if ok h then raw h else 0))≤R) :
    (∑ h∈Q.outcomes,Q.weight h*(if ok h then M h else 0))≤q*C+ID+R := by
  classical
  have h1 : (∑ h∈Q.outcomes,Q.weight h*(if ok h then M h else 0))≤
      (∑ h∈Q.outcomes,Q.weight h*
        ((if ok h then C else 0)+(if ok h then dirt h else 0)+(if ok h then raw h else 0))) := by
    apply Finset.sum_le_sum
    intro h hh
    apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
    cases e : ok h
    · simp [e]
    · simpa [e] using hM h hh e
  simp only [mul_add,Finset.sum_add_distrib] at h1
  have hW : (∑ h∈Q.outcomes,Q.weight h*(if ok h then C else 0))=prob Q ok*C := by
    unfold prob
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    cases e : ok h <;> simp [e,bit,mul_assoc]
  rw [hW] at h1
  exact h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hP hC) hD) hR)

end
end JSP960.TrueFourCycle
