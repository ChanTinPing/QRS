module

public import CriticalQueryReferenceActionVetoTV
public import CriticalQueryReferenceActionLatchedTV
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem finalHistory_unique {A : Type*} (n : ℕ) (h k : List A) (u v : Path A n)
    (H : finalHistory n h u=finalHistory n k v) : h=k ∧ u=v := by
  induction n generalizing h k with
  | zero =>
    refine ⟨H,?_⟩
    cases u
    cases v
    rfl
  | succ n ih =>
    have HH := ih (u.1::h) (v.1::k) u.2 v.2 H
    exact ⟨(List.cons.inj HH.1).2,Prod.ext (List.cons.inj HH.1).1 HH.2⟩

omit [Fintype V] [Fintype J] in
theorem referenceActionReportPath_observed
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x y : Finset V→Bool)
    (h : referenceActionAugmentedTape R g i y=referenceActionAugmentedTape R g i x) :
    referenceGraphReportPath (referenceActionOut R g W bin) i 0 y=
      referenceGraphReportPath (referenceActionOut R g W bin) i 0 x := by
  have H := referenceActionReportHistory_observed R g W i bin x y h
  let out := referenceActionOut R g W bin
  have hx := referenceGraphHistory_eq_final out i 0 x
  have hy := referenceGraphHistory_eq_final out i 0 y
  simp only [referenceGraphHistory,Nat.zero_add] at hx hy
  exact (finalHistory_unique i [] [] _ _ (hy.trans (H.trans hx.symm))).2

set_option maxHeartbeats 700000 in
/-- Whole-graph TF conditioning can be applied to the genuine marked
rank-bin path, not just to a tape lacking the supplemental marks. -/
theorem referenceAction_report_veto_tv
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (q : ℝ) (hp : 0<q) (hq : q<1) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let T := referenceGraphReportPath (referenceActionOut R g W bin) i 0
    let D := fun x => (referenceActionState R g x i).found
    let c := (1-q^3)^R.card.choose 3
    let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
    let d := q^3*mean p (fun x=>((D x).card:ℝ))*(R.card.choose 2:ℝ)
    E+d<c →
    EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pushMass T p.mass) (d/(c-E)+(E+d)/(c-(E+d))) := by
  classical
  dsimp only
  intro hh
  let τ := referenceActionAugmentedTape R g i
  let T := referenceGraphReportPath (referenceActionOut R g W bin) i 0
  let f (t : (ℕ×List (Finset V×Bool))×(Finset V→Option Bool)) :=
    if h : ∃ x,τ x=t then T (Classical.choose h) else T (fun _=>false)
  have hEq : f∘τ = T := by
    funext x
    have h : ∃ y,τ y=τ x := ⟨x,rfl⟩
    simp only [Function.comp_apply,f,dite_eq_left h]
    exact referenceActionReportPath_observed R g W i bin x (Classical.choose h) (Classical.choose_spec h)
  have H := referenceAction_veto_augmented_tv (β:=Path (VisibleFIFOReport J W) i) R g q hp hq i f hh
  change EventTVBound (pushMass (f∘τ) _) (pushMass (f∘τ) _) _ at H
  rw [hEq] at H
  exact H 

end
end JSP960.CriticalQuery.Reference
