module

public import Response.ER.Sites
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ} {P : Law}

structure Atomic (P : Law) where
  I : Type
  fin : Fintype I
  r : I → ℝ
  u : I → UnitInterval
  total : ∑ a, r a = 1
  pos : ∀ a, 0 ≤ r a
  represent : ∀ f : UnitInterval → ℝ, Continuous f →
    (∫ x, f x ∂P.toMeasure) = ∑ a, r a * f (u a)

attribute [instance] Atomic.fin

theorem Atomic.word_integral (A : Atomic P) (n : ℕ) (f : List ℝ → ℝ)
    (hf : Continuous (fun v : Fin n → UnitInterval => f (inputs v))) :
    (∫ v, f (inputs v) ∂listLaw P n) = words A.r A.u n f := by
  induction n generalizing f with
  | zero =>
    have : IsProbabilityMeasure (listLaw P 0) := by unfold listLaw; infer_instance
    simp [inputs,words]
  | succ n ih =>
    let m := P.toMeasure.prod (listLaw P n)
    let F (z : UnitInterval × (Fin n → UnitInterval)) := f (z.1.val :: inputs z.2)
    have hc : Continuous (fun z : UnitInterval × (Fin n → UnitInterval) =>
        Fin.cons (α := fun _ : Fin (n+1) => UnitInterval) z.1 z.2) := by
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero => simp; fun_prop
      | succ b => simp; fun_prop
    have hF : Continuous F := by
      apply (hf.comp hc).congr
      intro z
      simp [F,inputs,List.ofFn_succ]
    have : IsProbabilityMeasure (listLaw P n) := by unfold listLaw; infer_instance
    have he : (∫ v, f (inputs v) ∂listLaw P (n+1)) = ∫ z, F z ∂m := by
      unfold listLaw
      rw [← ((measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => UnitInterval)
        (fun _ => P.toMeasure) 0).symm).integral_comp']
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,F,inputs,
        List.ofFn_succ]
    have hg : Continuous (fun x : UnitInterval => ∫ v, F (x,v) ∂listLaw P n) := by
      simpa using continuous_parametric_integral_of_continuous (μ := listLaw P n)
        (f := fun x v => F (x,v)) hF isCompact_univ
    rw [he,integral_prod F (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),A.represent _ hg,words]
    apply sum_congr rfl
    intro a _
    congr 1
    exact ih (fun vs => (A.u a).val :: vs |> f) (hF.comp (continuous_const.prodMk continuous_id))

theorem Atomic.edge_integral (A : Atomic P) (hk : 2 ≤ k) :
    (∫ z, log (q k z.1 z.2) ∂(P.toMeasure.prod P.toMeasure)) =
      ∑ a, A.r a * ∑ b, A.r b * log (q k (A.u a) (A.u b)) := by
  let F (z : UnitInterval × UnitInterval) := log (q k z.1 z.2)
  have hc : Continuous F := (show Continuous (fun z : UnitInterval × UnitInterval =>
    q k z.1 z.2) by unfold q; fun_prop).log (fun z => (q_pos hk z.1 z.2).ne')
  have hg : Continuous (fun x => ∫ y, F (x,y) ∂P.toMeasure) :=
    by simpa using continuous_parametric_integral_of_continuous (μ := P.toMeasure)
        (f := fun x y => F (x,y)) hc isCompact_univ
  rw [integral_prod F (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    A.represent _ hg]
  apply sum_congr rfl
  intro a _
  exact congrArg (fun z => A.r a * z) (A.represent _ (hc.comp (continuous_const.prodMk continuous_id)))
end Response.ER
