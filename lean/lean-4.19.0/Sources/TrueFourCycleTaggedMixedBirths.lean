module

public import TrueFourCycleJobClockSplit
@[expose] public section

/-! The true physical first-introduction list has monotone job indices.
This keeps two different master arrays from silently imposing false
inequalities across their switch boundary. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def taggedMixedBirths (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) :
    List (MixedJob O C V) → List (ℕ × PivotVisit)
  | [] => []
  | J :: Js =>
    let tr := mixedJobTrace P k J
    (firstIntroductions seen (timelineVisits P tr)).map (fun a => (0,a)) ++
      (taggedMixedBirths P k (advance P seen tr) Js).map (fun a => (a.1+1,a.2))

theorem taggedMixedBirths_values (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) :
    (taggedMixedBirths P k seen Js).map Prod.snd =
      firstIntroductions seen (timelineVisits P (mixedTrace P k Js)) := by
  induction Js generalizing seen with
  | nil => rfl
  | cons J Js ih =>
    simp only [taggedMixedBirths,mixedTrace,List.map_append,List.map_map,Function.comp_def,
      timelineVisits_append,firstIntroductions_append]
    simp only [show (fun x : PivotVisit => x) = id from rfl,List.map_id]
    have hA : advance P seen (mixedJobTrace P k J) =
        seenAfter seen (timelineVisits P (mixedJobTrace P k J)) :=
      advance_eq_seenAfter P _ _
    rw [← hA]
    exact congrArg (fun z => firstIntroductions seen (timelineVisits P (mixedJobTrace P k J)) ++ z)
      (ih (advance P seen (mixedJobTrace P k J)))

theorem taggedMixedBirths_sources (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) :
    ∀ q ∈ taggedMixedBirths P k seen Js,
      ∃ J, Js[q.1]? = some J ∧ q.2 ∈ timelineVisits P (mixedJobTrace P k J) := by
  induction Js generalizing seen with
  | nil => simp [taggedMixedBirths]
  | cons J Js ih =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      exact ⟨J,rfl,(firstIntroductions_sublist _ _).subset ho⟩
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      obtain ⟨Q,hQ,htr⟩ := ih (advance P seen (mixedJobTrace P k J)) o ho
      exact ⟨Q,hQ,htr⟩

theorem taggedMixedBirths_job_order (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) :
    (taggedMixedBirths P k seen Js).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction Js generalizing seen with
  | nil => simp [taggedMixedBirths]
  | cons J Js ih =>
    simp only [taggedMixedBirths,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_of_forall (fun _ _ => le_rfl)
    · exact (ih (advance P seen (mixedJobTrace P k J))).imp (fun h => Nat.add_le_add_right h 1)
    · intro a ha b hb
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
      exact Nat.zero_le _


theorem taggedMixedBirths_job_split (P : Presentation O C g os) (k : ℕ)
    (seen : Finset ℕ) (Js : List (MixedJob O C V)) :
    ∀ q ∈ taggedMixedBirths P k seen Js,
      ∃ pre J post, Js = pre ++ J::post ∧ q.1 = pre.length ∧
        q.2 ∈ firstIntroductions (advance P seen (mixedTrace P k pre))
          (timelineVisits P (mixedJobTrace P k J)) := by
  induction Js generalizing seen with
  | nil => simp [taggedMixedBirths]
  | cons J Js ih =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      exact ⟨[],J,Js,rfl,rfl,ho⟩
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      obtain ⟨pre,Q,post,hQ,hLen,hMem⟩ := ih (advance P seen (mixedJobTrace P k J)) o ho
      refine ⟨J::pre,Q,post,by rw [hQ]; rfl,by simp [hLen],?_⟩
      change o.2 ∈ firstIntroductions (advance P seen (mixedJobTrace P k J ++ mixedTrace P k pre))
        (timelineVisits P (mixedJobTrace P k Q))
      rw [advance_append]
      exact hMem

end
end JSP960.TrueFourCycle


