module

public import CriticalQueryReferenceVisiblePathLaw
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

omit [Fintype Ω] [Fintype A] [DecidableEq A] in
theorem referenceGraphHistory_eq_final (out : ℕ→Ω→A) (n k : ℕ) (x : Ω) :
    finalHistory n (referenceGraphHistory out k x) (referenceGraphReportPath out n k x)=
      referenceGraphHistory out (k+n) x := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change finalHistory n (referenceGraphHistory out (k+1) x) (referenceGraphReportPath out n (k+1) x)=_
    rw [ih,show k+1+n=k+(n+1) by omega]

/-- Compare the physical iid reference graph's observable tape to the
same predictable ideal as the true process. The failure event is paid
under the single original graph law, not under a new product over
unobservable histories. -/
theorem reference_graph_visible_TV (p : FiniteLaw Ω) (out : ℕ→Ω→A)
    (K L : List A→FiniteLaw A)
    (hOne : ∀ k h a,eventProb p (fun x => referenceGraphHistory out k x=h∧out k x=a)=
      eventProb p (fun x => referenceGraphHistory out k x=h)*(K h).mass a)
    (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pushMass (referenceGraphReportPath out n 0) p.mass) (pathLaw L [] n).mass
      (eventProb p (fun x => ¬ (remain K L e (referenceGraphHistory out n x)).isSome)+√e) := by
  classical
  have hPath := reference_graph_visible_path_law p out K hOne n
  have H := eventTVBound_of_predictable_stop K L he n
  have hTail : failMass (pathLaw K [] n) (fun w => (remain K L e (finalHistory n [] w)).isSome) =
      eventProb p (fun x => ¬ (remain K L e (referenceGraphHistory out n x)).isSome) := by
    have H₀ : failMass (pathLaw K [] n) (fun w => (remain K L e (finalHistory n [] w)).isSome) =
        eventProb (pathLaw K [] n) (fun w => ¬(remain K L e (finalHistory n [] w)).isSome) := by
      rw [failMass,eventProb,sum_filter]
      exact sum_congr rfl (fun w _ => by
        by_cases hw : (remain K L e (finalHistory n [] w)).isSome=true <;> simp [hw])
    rw [H₀,←hPath,reference_event_mapLaw]
    congr 1
    funext x
    have hG := referenceGraphHistory_eq_final out n 0 x
    simp only [referenceGraphHistory,Nat.zero_add] at hG
    change finalHistory n [] (referenceGraphReportPath out n 0 x)=referenceGraphHistory out n x at hG
    change (¬(remain K L e (finalHistory n [] (referenceGraphReportPath out n 0 x))).isSome) =_
    rw [hG]
  rw [hTail,←hPath] at H
  exact H

end
end JSP960.CriticalQuery.Reference
