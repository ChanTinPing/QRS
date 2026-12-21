module

public import TerminalDegreeActualSharedPathLaw
public import TerminalDegreeFiniteRecordAlphabet
@[expose] public section

/-! Common finite alphabet for the literal shared tape and independent
private tape. Both records have bounded length because they never
repeat a *physical* key, even on the private tape. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable JSP960.BookSingleSurvival Catalog
noncomputable section
variable {A E K O V T : Type*} [DecidableEq K] [Fintype K]

def degreePackedRecord
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) :
    DegreeFiniteRecord O V T (Fintype.card K) := by
  classical
  let z := degreeLogEval physical key reject x S [] p
  have hN := degree_censored_log_nodup_physical physical key reject x p S []
  have hC := card_le_univ (z.1.map (fun q=>physical q.1)).toFinset
  rw [List.toFinset_card_of_nodup hN,List.length_map] at hC
  exact (⟨z.1,hC⟩,z.2)

theorem degree_packed_record_erase
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) :
    degreeDropLogBound (degreePackedRecord physical key reject x p S)=
      degreeLogEval physical key reject x S [] p := rfl

abbrev DegreePacked (O V T K : Type*) [Fintype K] :=
  DegreeFiniteRecord O V T (Fintype.card K)

variable [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

theorem degree_packed_next_record_atom
    (P : K→FiniteLaw V) (physical : A→O→K)
    (reject : List (A×DegreePacked O V T K)→A→List (O×V)→O→Bool)
    (p : List (A×DegreePacked O V T K)→A→Program O V T)
    (old : List (A×DegreePacked O V T K)→A→Finset K)
    (obs : List (A×DegreePacked O V T K)) (a : A) (b : DegreePacked O V T K)
    (hOld : ∀ o,physical a o∈degreeReadTrialKeys
      (fun _ u v=>degreeObservedRecordKeys (physical u) (degreeDropLogBound v)) [] obs →
      physical a o∈old obs.reverse a) :
    let run := fun h a x=>degreePackedRecord (physical a) (physical a) (reject h a) x (p h a) (old h a)
    probability (piLaw P) (degreeFitsHistory run [] (obs++[(a,b)]))=
      probability (piLaw P) (degreeFitsHistory run [] obs)*
        probability (piLaw (P∘physical a)) (fun x=>
          degreePackedRecord (physical a) id (reject obs.reverse a) x (p obs.reverse a) (old obs.reverse a)=b) := by
  classical
  dsimp only
  let run := fun h a x=>degreePackedRecord (physical a) (physical a) (reject h a) x (p h a) (old h a)
  let X := degreeFitsHistory run [] obs
  let S := degreeReadTrialKeys
    (fun _ u v=>degreeObservedRecordKeys (physical u) (degreeDropLogBound v)) [] obs
  have hA : degreeFitsHistory run [] (obs++[(a,b)])=(fun y=>X y ∧ run obs.reverse a y=b) := by
    funext y
    exact propext (by simpa only [List.append_nil] using degree_fits_history_append run [] obs a b y)
  change probability (piLaw P) (degreeFitsHistory run [] (obs++[(a,b)]))=probability (piLaw P) X*_
  rw [hA]
  by_cases hEx : ∃ x,X x
  · obtain ⟨x,hx⟩:=hEx
    have hEq : X=degreeReadFibre S x := by
      funext y
      apply propext
      have hm (h) (u) : run h u y=run h u x ↔
          ∀ k∈degreeObservedRecordKeys (physical u) (degreeDropLogBound (run h u x)),y k=x k := by
        change _ ↔ ∀ k∈degreeObservedRecordKeys (physical u) (degreeDropLogBound
          (degreePackedRecord (physical u) (physical u) (reject h u) x (p h u) (old h u))),y k=x k
        rw [←degree_drop_log_bound_injective.eq_iff,degree_packed_record_erase,degree_packed_record_erase]
        exact degree_observed_record_key_fibre _ _ _ _ _ _ _ []
      have he := degree_trials_are_exact_cylinder run
        (fun _ u v=>degreeObservedRecordKeys (physical u) (degreeDropLogBound v)) x y hm [] (obs.map Prod.fst)
      change degreeTrials run x [] (obs.map Prod.fst)=obs at hx
      rw [hx] at he
      exact he
    rw [hEq]
    have h1 := degree_private_record_on_physical_fibre P (physical a) (physical a) (reject obs.reverse a)
      (fun z=>decide (z=degreeDropLogBound b)) (p obs.reverse a) (old obs.reverse a) [] S x hOld (fun _ _ he=>he)
    simp only [decide_eq_true_eq] at h1
    convert h1 using 1
    · congr 1
      funext z
      apply propext
      change (degreeReadFibre S x z ∧ degreePackedRecord (physical a) (physical a) _
        z (p obs.reverse a) (old obs.reverse a)=b) ↔ _
      rw [←degree_drop_log_bound_injective.eq_iff,degree_packed_record_erase]
    · congr 2
      funext z
      apply propext
      rw [←degree_drop_log_bound_injective.eq_iff,degree_packed_record_erase]
  · have hX : X=(fun _=>False) := funext (fun y=>propext ⟨fun h=>hEx ⟨y,h⟩,False.elim⟩)
    simp [hX,probability_const]

#print axioms degree_packed_next_record_atom
end
end JSP960.TerminalDegreeAdaptive
