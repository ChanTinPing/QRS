module

public import CriticalQueryActualLateNativeForestSplice
public import CriticalQueryTrueResidualForestActualFrozenUniform
@[expose] public section

/-! Averaging an exact frozen physical fibre. Extra conditioning on the
physical pins (and on a good acyclicity indicator, if used) increases
the conditional TV upper bound; its budget is averaged under the real
sample exactly once. The comparator depends only on the observed key. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {X A K L : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [DecidableEq A] [DecidableEq K] in
theorem native_joint_same_key_tv_exact
    (P : FiniteLaw K) (J H : K→FiniteLaw A) :
    halfMassL1 (join P J) (join P H)=pathMean P (fun k=>halfMassL1 (J k) (H k)) := by
  unfold halfMassL1 pathMean
  rw [Fintype.sum_prod_type]
  simp only [join,←mul_sub,abs_mul,abs_of_nonneg (P.nonneg _),←mul_sum,sum_div,mul_div_assoc]

omit [DecidableEq X] in
theorem native_join_conditional_read_exact (P : FiniteLaw X) (key : X→K) (read : X→A) :
    join (mapLaw P key) (fun k=>mapLaw (nativeFiniteKeyFibre P key k) read)=
      mapLaw P (fun x=>(key x,read x)) := by
  classical
  apply finite_law_eq_of_path_means
  intro u
  rw [pathMean_join_exact,pathMean_mapLaw]
  have h (k : K) :
      pathMean (mapLaw (nativeFiniteKeyFibre P key k) read) (fun a=>u (k,a))=
      pathMean (nativeFiniteKeyFibre P key k) (fun x=>u (k,read x)) := pathMean_mapLaw _ _ _
  simp_rw [h]
  exact native_key_fibre_mean P key (fun k x=>u (k,read x))

omit [DecidableEq X] in
theorem native_join_refined_reference_exact (P : FiniteLaw X)
    (fine : X→L) (coarse : L→K) (J : K→FiniteLaw A) :
    mapLaw (join (mapLaw P fine) (J ∘ coarse)) (fun p=>(coarse p.1,p.2))=
      join (mapLaw P (coarse ∘ fine)) J := by
  classical
  apply finite_law_eq_of_path_means
  intro u
  rw [pathMean_mapLaw,pathMean_join_exact,pathMean_join_exact]
  change pathMean (mapLaw P fine) (fun l=>pathMean (J (coarse l)) (fun y=>u (coarse l,y)))=
    pathMean (mapLaw P (coarse ∘ fine)) (fun l=>pathMean (J l) (fun y=>u (l,y)))
  rw [pathMean_mapLaw,pathMean_mapLaw]
  rfl

omit [DecidableEq X] in
theorem native_weighted_conditional_tv_under_refinement
    (P : FiniteLaw X) (fine : X→L) (coarse : L→K) (read : X→A) (J : K→FiniteLaw A) :
    pathMean (mapLaw P (coarse ∘ fine))
      (fun k=>halfMassL1 (mapLaw (nativeFiniteKeyFibre P (coarse ∘ fine) k) read) (J k))≤
    pathMean (mapLaw P fine)
      (fun l=>halfMassL1 (mapLaw (nativeFiniteKeyFibre P fine l) read) (J (coarse l))) := by
  classical
  rw [←native_joint_same_key_tv_exact,←native_joint_same_key_tv_exact]
  rw [native_join_conditional_read_exact,native_join_conditional_read_exact,
    ←native_join_refined_reference_exact P fine coarse J]
  have he : mapLaw P (fun x=>(coarse (fine x),read x))=
      mapLaw (mapLaw P (fun x=>(fine x,read x))) (fun p=>(coarse p.1,p.2)) := by
    rw [map_comp_law]
    rfl
  simp only [Function.comp_apply]
  rw [he]
  exact halfMassL1_mapLaw_contraction _ _ _

omit [DecidableEq X] in
theorem native_conditional_tv_loose_bad_gates
    (P : FiniteLaw X) (fine : X→L) (coarse : L→K) (read : X→A) (J : K→FiniteLaw A)
    (good : L→Prop) (e : L→ℝ)
    (hBound : ∀ l,0<(mapLaw P fine).mass l→ good l→
      halfMassL1 (mapLaw (nativeFiniteKeyFibre P fine l) read) (J (coarse l))≤e l) :
    pathMean (mapLaw P (coarse ∘ fine))
      (fun k=>halfMassL1 (mapLaw (nativeFiniteKeyFibre P (coarse ∘ fine) k) read) (J k))≤
      pathMean P (fun x=>if good (fine x) then e (fine x) else 1) := by
  classical
  refine (native_weighted_conditional_tv_under_refinement P fine coarse read J).trans ?_
  have hMean : pathMean (mapLaw P fine) (fun l=>if good l then e l else 1)=
      pathMean P (fun x=>if good (fine x) then e (fine x) else 1) := pathMean_mapLaw _ _ _
  rw [←hMean]
  unfold pathMean
  apply sum_le_sum
  intro l _
  dsimp only
  by_cases hP : 0<(mapLaw P fine).mass l
  · apply mul_le_mul_of_nonneg_left _ hP.le
    by_cases hg : good l
    · rw [ite_eq_left hg]
      exact hBound l hP hg
    · rw [ite_eq_right hg]
      exact native_halfMassL1_unit _ _
  · rw [le_antisymm (le_of_not_gt hP) ((mapLaw P fine).nonneg l),zero_mul,zero_mul]

#print axioms native_weighted_conditional_tv_under_refinement
#print axioms native_conditional_tv_loose_bad_gates
end
end JSP960.CriticalQuery.FixedSample

