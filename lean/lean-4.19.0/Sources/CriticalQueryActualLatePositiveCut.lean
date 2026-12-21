module

public import CriticalQueryActualLateDelayedReportTV
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- A conditional replay only requires checking old histories which have
positive probability of occurring in the same physical process. -/
def finitePositiveCut (P : FiniteLaw X) : FiniteLaw {x // 0<P.mass x} := by
  classical
  refine ⟨fun x=>P.mass x.val,fun x=>P.nonneg x.val,?_⟩
  change (∑ x : {x // 0<P.mass x}, P.mass x.val)=1
  have hU : (univ : Finset {x // 0<P.mass x})=(univ : Finset X).subtype (fun x=>0<P.mass x) := by
    ext x
    simp
  rw [hU,Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_filter_of_ne (p := fun x=>0<P.mass x) (fun x _ hx=>lt_of_le_of_ne (P.nonneg x) (Ne.symm hx))]
  exact P.total

theorem path_mean_positive_cut (P : FiniteLaw X) (f : X→ℝ) :
    pathMean (finitePositiveCut P) (fun x=>f x.val)=pathMean P f := by
  classical
  unfold pathMean
  change (∑ x : {x // 0<P.mass x},P.mass x.val*f x.val)=_
  have hU : (univ : Finset {x // 0<P.mass x})=(univ : Finset X).subtype (fun x=>0<P.mass x) := by
    ext x
    simp
  rw [hU,Finset.sum_subtype_eq_sum_filter (fun x=>P.mass x*f x),Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : 0<P.mass x
  · simp [hx]
  · have hz : P.mass x=0 := le_antisymm (le_of_not_gt hx) (P.nonneg x)
    simp [hx,hz]

omit [DecidableEq Y] in
theorem map_join_finite_positive_cut (P : FiniteLaw X) (Q : X→FiniteLaw Y)
    {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X×Y→Z) :
    mapLaw (join (finitePositiveCut P) (fun a=>Q a.val)) (fun z=>f (z.1.val,z.2))=
    mapLaw (join P Q) f := by
  apply finite_law_eq_of_path_means
  intro g
  rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  exact path_mean_positive_cut P (fun x=>pathMean (Q x) (fun y=>g (f (x,y))))

#print axioms map_join_finite_positive_cut
end
end JSP960.CriticalQuery.Predictable

