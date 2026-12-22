module

public import CriticalQueryActualLateNativeResidualLaws
public import CriticalQueryActualLateOrderedStoppedResidual
@[expose] public section

/-! Occupation measure of the exact finite, *stopped* native hole
law. No factor T is paid for a uniform bound at the random stop. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeStopHoleWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K j : ℕ) : ℝ :=
  pathMean (orderedTrueTape G W j T)
    (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then 1 else 0)

theorem native_stop_hole_total_weight_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2) :
    (∑ j∈range (n+1),nativeStopHoleWeight G T W K j)≤1 := by
  classical
  let Q := orderedSampleJoint G T W n
  let I (j : ℕ) (x : Finset V×Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
    if firstLateEmpty K n (mapPath Prod.fst n x.2)=some j then 1 else 0
  have he (j : ℕ) (hj : j∈range (n+1)) :
      nativeStopHoleWeight G T W K j=pathMean Q (I j) := by
    have hj' : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
    have h := ordered_sample_first_late_empty_residual G T W K n j hj' hCap (fun _ _=>(1:ℝ))
    dsimp only at h
    unfold nativeStopHoleWeight
    rw [show I j=(fun x=>if firstLateEmpty K n (mapPath Prod.fst n x.2)=some j then 1 else 0) from rfl]
    symm
    refine h.trans ?_
    apply congrArg (pathMean (orderedTrueTape G W j T))
    funext x
    split
    · exact finite_path_mean_const _ _
    · rfl
  calc
    _=∑ j∈range (n+1),pathMean Q (I j) := sum_congr rfl he
    _=pathMean Q (fun x=>∑ j∈range (n+1),I j x) := by
      unfold pathMean
      simp only [mul_sum]
      exact sum_comm
    _≤1 := by
      rw [←finite_path_mean_const Q 1]
      unfold pathMean
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg x)
      unfold I
      cases h : firstLateEmpty K n (mapPath Prod.fst n x.2) with
      | none => simp [h]
      | some j =>
        simp only [h,Option.some.injEq,Finset.sum_ite_eq]
        split <;> norm_num

theorem native_stop_hole_average_bill (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W K n : ℕ)
    (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (cost : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→ℝ) (E : ℝ) (hE : 0≤E)
    (hCost : ∀ j≤n,∀ w,0<(orderedTrueTape G W j T).mass w →
      firstLateEmpty K j (mapPath Prod.fst j w)=some j → cost j w≤E) :
    (∑ j∈range (n+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j then cost j w else 0))≤E := by
  classical
  have hT := native_stop_hole_total_weight_le_one G T W K n hCap
  calc
    _≤∑ j∈range (n+1),E*nativeStopHoleWeight G T W K j := by
      apply sum_le_sum
      intro j hj
      unfold nativeStopHoleWeight pathMean
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      let P := orderedTrueTape G W j T
      by_cases hw : 0<P.mass w
      · by_cases h : firstLateEmpty K j (mapPath Prod.fst j w)=some j
        · simp only [h,ite_true,mul_one]
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left
            (hCost j (Nat.le_of_lt_succ (mem_range.mp hj)) w hw h) hw.le
        · simp [h]
      · have h : P.mass w=0 := le_antisymm (not_lt.mp hw) (P.nonneg _)
        change P.mass w*_≤E*(P.mass w*_)
        rw [h]
        simp
    _≤E := by rw [←mul_sum]; exact (mul_le_mul_of_nonneg_left hT hE).trans_eq (mul_one _)

#print axioms native_stop_hole_total_weight_le_one
#print axioms native_stop_hole_average_bill
end
end JSP960.CriticalQuery.FixedSample
