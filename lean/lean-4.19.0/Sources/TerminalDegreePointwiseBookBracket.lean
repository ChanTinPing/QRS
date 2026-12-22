module

public import TerminalDegreeTieRobustProxy
public import TerminalDegreePrivateKernelTransfer
@[expose] public section

/-! Whole truthful sampled-seed and censored report counts are bracketed
pathwise, with their own exact histories. The inequality is on the very
same root run, not on two separately sampled binomial totals. -/
namespace JSP960.TerminalDegreeAdaptive
open CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {A B : Type*}

def degreeAlignedTrialBrackets
    (truth : A→Bool) (lower upper : List B→B→Bool) :
    (n : ℕ)→List B→Path A n→Path B n→Prop
  | 0,_,_,_=>True
  | n+1,h,z,w=>
    ((lower h w.1=true→truth z.1=true) ∧ (truth z.1=true→upper h w.1=true)) ∧
    degreeAlignedTrialBrackets truth lower upper n (w.1::h) z.2 w.2

theorem degree_bit_monotone_of_implies (u v : Bool) (h : u=true→v=true) :
    degreeTrialBit u≤degreeTrialBit v := by
  cases u <;> cases v <;> simp_all [degreeTrialBit]

theorem degree_score_all_steps_index_irrelevant (mark : List A→A→ℝ) (n i j : ℕ)
    (h : List A) (z : Path A n) :
    score mark (fun _=>true) n i h z=score mark (fun _=>true) n j h z := by
  induction n generalizing i j h with
  | zero => rfl
  | succ n ih =>
    simpa only [score,ite_true] using congrArg (fun x=>mark h z.1+x) (ih (i+1) (j+1) (z.1::h) z.2)
  
theorem degree_trial_count_succ (mark : List A→A→Bool) (n : ℕ)
    (h : List A) (z : Path A (n+1)) :
    degreeTrialCount mark (n+1) h z =
      degreeTrialBit (mark h z.1)+degreeTrialCount mark n (z.1::h) z.2 := by
  unfold degreeTrialCount
  simp only [score,ite_true]
  rw [degree_score_all_steps_index_irrelevant _ _ 1 0]

theorem degree_aligned_counts_bracket (truth : A→Bool) (lower upper : List B→B→Bool)
    (n : ℕ) (s : List A) (h : List B) (z : Path A n) (w : Path B n)
    (hb : degreeAlignedTrialBrackets truth lower upper n h z w) :
    degreeTrialCount lower n h w≤degreeTrialCount (fun _ a=>truth a) n s z ∧
      degreeTrialCount (fun _ a=>truth a) n s z≤degreeTrialCount upper n h w := by
  induction n generalizing s h with
  | zero => simp [degreeTrialCount,score]
  | succ n ih =>
    obtain ⟨⟨hL,hU⟩,hB⟩:=hb
    have hh := ih (z.1::s) (w.1::h) z.2 w.2 hB
    simp only [degree_trial_count_succ]
    constructor
    · exact add_le_add (degree_bit_monotone_of_implies _ _ hL) hh.1
    · exact add_le_add (degree_bit_monotone_of_implies _ _ hU) hh.2

#print axioms degree_aligned_counts_bracket
end
end JSP960.TerminalDegreeAdaptive
