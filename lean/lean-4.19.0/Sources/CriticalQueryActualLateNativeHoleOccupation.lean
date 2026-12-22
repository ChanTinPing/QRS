module

public import CriticalQueryActualLateNativeTrueCompletionTV
@[expose] public section

/-! The occupation formula is the expectation of a single cost on the
actual full tape, with zero contribution from tapes not stopping. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeCostOnFirstLateEmpty {W : ℕ} (K n : ℕ)
    (cost : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ)
    (w : Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
  match firstLateEmpty K n (mapPath Prod.fst n w) with
  | none=>0
  | some j=>if h : j≤n then cost j (takeTape n j h w) else 0

set_option maxHeartbeats 1300000 in
theorem native_stop_cost_as_single_horizon_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ)
    (cost : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ) :
    (∑ j∈range (n+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then cost j w else 0))=
      pathMean (orderedTrueTape G W n T) (nativeCostOnFirstLateEmpty K n cost) := by
  classical
  let Q := orderedTrueTape G W n T
  let c (j : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
    if h : j≤n then
      if firstLateEmpty K n (mapPath Prod.fst n w)=some j then cost j (takeTape n j h w) else 0
    else 0
  calc
    _=∑ j∈range (n+1),pathMean Q (c j) := by
      apply sum_congr rfl
      intro j hj
      have h : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
      let f (w : Path (IntegerAction W×OrderedArrival W V) j) : ℝ :=
        if firstLateEmpty K j (mapPath Prod.fst j w)=some j then cost j w else 0
      have he : c j=f ∘ takeTape n j h := by
        funext w
        simp only [c,dite_eq_left h,Function.comp_apply,f,
          ordinal_first_late_empty_on_fine_prefix K n j h w]
      have ht : mapLaw Q (takeTape n j h)=orderedTrueTape G W j T := by
        unfold Q
        have ht₁ : orderedTrueTape G W n T=pathLaw (orderedTrueKernel G T W) [] n :=
          ordered_true_tape_is_path_law G T W n []
        have ht₂ : orderedTrueTape G W j T=pathLaw (orderedTrueKernel G T W) [] j :=
          ordered_true_tape_is_path_law G T W j []
        rw [ht₁,ht₂]
        apply generic_take_tape_law
      rw [he,←pathMean_mapLaw,ht]
    _=pathMean Q (fun w=>∑ j∈range (n+1),c j w) := by
      unfold pathMean
      simp only [mul_sum]
      exact sum_comm
    _=pathMean Q (nativeCostOnFirstLateEmpty K n cost) := by
      apply congrArg (pathMean Q)
      funext w
      unfold nativeCostOnFirstLateEmpty
      cases h : firstLateEmpty K n (mapPath Prod.fst n w) with
      | none =>
        simp only [c,h,reduceCtorEq,ite_false,dite_eq_ite]
        simp
      | some j =>
        have hj : j∈range (n+1) :=
          (mem_filter.mp (((first_late_empty_exact K n (mapPath Prod.fst n w)).2 j h).1)).1
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        change (∑ b∈range (n+1),c b w)=(if h' : j≤n then cost j (takeTape n j h' w) else 0)
        rw [dite_eq_left hj',sum_eq_single j]
        · simp [c,h,hj']
        · intro b hb hb'
          have hb'' : b≤n := Nat.le_of_lt_succ (mem_range.mp hb)
          simp [c,h,hb'.symm,hb'']
        · exact fun hn=>(hn hj).elim

theorem native_actual_stop_hole_tv_as_single_horizon_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ) (d : V) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    nativeActualStopHoleTV G T W K n d q hq h1=
      pathMean (orderedTrueTape G W n T) (nativeCostOnFirstLateEmpty K n
        (fun j w=>
          let F := orderedForwardCursor G W j T w
          halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
            (nativeERResidualLabelledLaw F.quota q hq h1))) := by
  unfold nativeActualStopHoleTV
  apply native_stop_cost_as_single_horizon_mean

#print axioms native_stop_cost_as_single_horizon_mean
#print axioms native_actual_stop_hole_tv_as_single_horizon_mean
end
end JSP960.CriticalQuery.FixedSample
