module

public import TrueFourCycleNonincidentWordOnlyOld
public import BookJointSurvivalPositivePath
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

def wordOldBits : Finset ℕ → List PivotVisit → List Bool
  | _,[] => []
  | seen,v::vs => decide (v.third∈seen) :: wordOldBits (insert v.third seen) vs

theorem word_only_exact_visits
    (P : Presentation O C g os) (jobs : List (ForwardPaidJob O C)) :
    timelineVisits P (forwardPaidCompilation P 0 jobs) =
      jobs.map (fun j=>visit P j.caller j.offer) := by
  induction jobs with
  | nil => rfl
  | cons j js ih =>
      change timelineVisits P (forwardPaidBlock P 0 j++forwardPaidCompilation P 0 js)=_
      rw [timelineVisits_append,ih]
      rfl

theorem word_old_bits_exact_length (seen : Finset ℕ) (V : List PivotVisit) :
    (wordOldBits seen V).length=V.length := by
  induction V generalizing seen with
  | nil => rfl
  | cons v vs ih => simp [wordOldBits,ih]

theorem word_only_old_and_birth_partition (seen : Finset ℕ) (V : List PivotVisit) :
    ((wordOldBits seen V).filter id).length+(firstIntroductions seen V).length=V.length := by
  induction V generalizing seen with
  | nil => rfl
  | cons v vs ih =>
      have hTail := ih (insert v.third seen)
      by_cases hv : v.third∈seen <;> simp [wordOldBits,firstIntroductions,hv] at hTail ⊢ <;> omega

/-- The bit at an actual job index is precisely the old-mark predicate
of the recompiled word with fuel zero. -/
theorem word_only_old_bit_at_index
    (P : Presentation O C g os) (jobs : List (ForwardPaidJob O C))
    (seen : Finset ℕ) (i : Fin jobs.length) :
    let V := timelineVisits P (forwardPaidCompilation P 0 jobs)
    let bits := wordOldBits seen V
    let j : Fin bits.length := ⟨i.val,by simp [bits,V,word_old_bits_exact_length,word_only_exact_visits]⟩
    bits.get j=true ↔ i∈forwardOldJobs P 0 seen jobs := by
  induction jobs generalizing seen with
  | nil => exact Fin.elim0 i
  | cons a tail ih =>
      refine Fin.cases ?_ (fun j=>?_ ) i
      · change decide ((visit P a.caller a.offer).third∈seen)=true ↔ _
        simp only [forwardOldJobs,Finset.mem_filter,Finset.mem_univ,true_and]
        simp [forwardPaidCompilation]
      · have hh := ih (insert (visit P a.caller a.offer).third seen) j
        simp only [forwardOldJobs,Finset.mem_filter,Finset.mem_univ,true_and] at hh ⊢
        simpa [word_only_exact_visits,wordOldBits,List.take_succ_cons,
           forwardPaidCompilation,forwardPaidBlock,advance_append,timed] using hh

end
end JSP960.TrueFourCycle
