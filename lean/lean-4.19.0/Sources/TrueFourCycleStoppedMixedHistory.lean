module

public import TrueFourCycleMixedPrecedingAssay
public import BookJointSurvivalStoppedNative
@[expose] public section

/-! Stop a genuine mixed history at the first required excess.
The last action is a fresh physical invocation in one exact source job.
Different jobs can repeat the same action, so only the local job
requires uniqueness when recovering the preceding full-horizon assay. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem mixedTrace_position_exact_prefix
    (P : Presentation O C g os) (k : ℕ) (Js : List (MixedJob O C V)) (i : ℕ)
    (hi : i < (mixedTrace P k Js).length) :
    ∃ pre J post j, ∃ hj : j < (mixedJobTrace P k J).length,
      Js = pre ++ J::post ∧
      i = (mixedTrace P k pre).length+j ∧
      (mixedTrace P k Js).take (i+1) =
        mixedTrace P k pre ++ (mixedJobTrace P k J).take (j+1) ∧
      (mixedTrace P k Js)[i] = (mixedJobTrace P k J)[j] := by
  induction Js generalizing i with
  | nil => simp [mixedTrace] at hi
  | cons A Js ih =>
    let U := mixedJobTrace P k A
    let W := mixedTrace P k Js
    change i < (U ++ W).length at hi
    by_cases h : i < U.length
    · refine ⟨[],A,Js,i,h,rfl,by simp [mixedTrace],?_,?_⟩
      · change (U ++ W).take (i+1) = U.take (i+1)
        exact List.take_append_of_le_length (by omega)
      · change (U ++ W)[i] = U[i]
        exact List.getElem_append_left h
    · let i' := i-U.length
      have hi' : i' < W.length := by simp only [List.length_append] at hi; dsimp [i']; omega
      obtain ⟨pre,J,post,j,hj,hJs,hEq,hTake,hAt⟩ := ih i' hi'
      have hLen : i = U.length+i' := by dsimp [i']; omega
      refine ⟨A::pre,J,post,j,hj,by simp [hJs],?_,?_,?_⟩
      · change i = (U ++ mixedTrace P k pre).length+j
        simp only [List.length_append]
        omega
      · change (U ++ W).take (i+1) =
          (U ++ mixedTrace P k pre) ++ (mixedJobTrace P k J).take (j+1)
        have hN : i+1 = U.length+(i'+1) := by omega
        rw [hN,List.take_length_add_append]
        change U ++ (mixedTrace P k Js).take (i'+1) = _
        rw [hTake,List.append_assoc]
      · change (U ++ W)[i] = (mixedJobTrace P k J)[j]
        rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        exact hAt

theorem mixedTrace_first_extra_crossing_localized
    (P : Presentation O C g os) (k : ℕ) (Js : List (MixedJob O C V))
    (seed : Finset Edge) (seen : Finset ℕ) (q : ℕ)
    (hStart : (extraSnapshot P seed seen []).card < q)
    (hFull : q ≤ (extraSnapshot P seed seen (mixedTrace P k Js)).card) :
    ∃ i c o pre J post j,
      Js = pre ++ J::post ∧
      i = (mixedTrace P k pre).length+j ∧
      (mixedTrace P k Js).take (i+1) =
        mixedTrace P k pre ++ ((mixedJobTrace P k J).take j ++ [Action.invoke c o]) ∧
      (visit P c o).third ∉ advance P seen ((mixedTrace P k Js).take i) ∧
      (∀ v ≤ i, (extraSnapshot P seed seen ((mixedTrace P k Js).take v)).card < q) ∧
      q ≤ (extraSnapshot P seed seen ((mixedTrace P k Js).take (i+1))).card := by
  obtain ⟨i,c,o,hi,he,hBirth,hOld,hNew⟩ := first_crossing_is_fresh P q hStart hFull
  obtain ⟨pre,J,post,j,hj,hJs,hLen,hPrefix,hAt⟩ :=
    mixedTrace_position_exact_prefix P k Js i hi
  have hX : (mixedTrace P k Js)[i] = Action.invoke c o := by
    have hEq := (List.take_succ_eq_append_getElem hi).symm.trans he
    exact List.singleton_inj.mp (List.append_cancel_left hEq)
  refine ⟨i,c,o,pre,J,post,j,hJs,hLen,?_,hBirth,hOld,hNew⟩
  rw [hPrefix,List.take_succ_eq_append_getElem hj,← hAt,hX]

/-- Recovery is inside the particular source job; consequently a repeated
logical invocation in a different priority ledger cannot accidentally
supply the positive off-core assay. -/
theorem stopped_local_mixed_job_preceding
    (P : Presentation O C g os) (k : ℕ) (J : MixedJob O C V)
    (hRaw : ¬ RawReach J.get P.catalog P.next k J.root J.cutoff)
    (hN : (mixedJobTrace P k J).Nodup)
    {ys : List (Action C O)} (hPrefix : ys <+: mixedJobTrace P k J)
    {c : C} {o : O} (hLast : Action.invoke c o ∈ ys) :
    (timed J.get P.catalog P.next k c (J.get o)).2 = true ∧
      ∃ before gap after,
        ys = before ++ ((timed J.get P.catalog P.next k c (J.get o)).1 ++
          (gap ++ Action.invoke c o::after)) := by
  obtain ⟨d,hd,l,m,n,hNo,hP,hBlock⟩ :=
    timed_preceding_block_and_local_raw_bound J.get P.catalog P.next k J.root J.cutoff
      hRaw (hPrefix.subset hLast)
  have hEq := timed_agrees_above_raw_bound J.get P.catalog P.next d d k c
    (J.get o) le_rfl hd hNo
  rw [hEq] at hP hBlock
  let pref := l ++ ((timed J.get P.catalog P.next k c (J.get o)).1 ++ m)
  have hLocal : mixedJobTrace P k J = pref ++ Action.invoke c o::n := by
    simpa only [mixedJobTrace,pref,List.append_assoc] using hBlock
  rw [hLocal] at hN hPrefix
  obtain ⟨tail,htail⟩ := prefix_through_unique_event hN hPrefix hLast
  exact ⟨hP,l,m,tail,by simpa only [pref,List.append_assoc,List.singleton_append] using htail.symm⟩

end
end JSP960.TrueFourCycle
