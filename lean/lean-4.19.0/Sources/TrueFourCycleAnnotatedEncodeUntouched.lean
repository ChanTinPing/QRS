module

public import TrueFourCycleAnnotatedUnreadKernel
@[expose] public section

/-! The first-read permutation preserves every not-yet-read
occurrence coordinate, not just the scores in the stopped prefix.
Consequently an additional reward on explicitly untouched effective
lanes is transported without recomputing their random clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
open AnnotatedProgram

variable {Q K V A E : Type*} [DecidableEq Q] [DecidableEq K]

def encoderGet (kind : Q→K) (s : Seen Q K) (x : Tape Q K V) (q : Q) : V :=
  if s (kind q)=some q then x (.inr (kind q)) else x (.inl q)

theorem encoderGet_register (kind : Q→K) (s : Seen Q K) (x : Tape Q K V) (q : Q)
    (hq : s (kind q)=none) :
    encoderGet kind (remember s (kind q) q) (exchange q (kind q) x)=encoderGet kind s x := by
  funext p
  by_cases hp : p=q
  · subst p
    simp [encoderGet,hq]
  · by_cases hk : kind p=kind q
    · have hreg : remember s (kind q) q (kind p)=some q := by rw [hk,remember_here]
      simp [encoderGet,hk,hq,Ne.symm hp,exchange_other_left hp]
    · by_cases he : s (kind p)=some p
      · simp [encoderGet,remember_else hk,he,exchange_other_right q hk]
      · simp [encoderGet,remember_else hk,he,exchange_other_left hp]

theorem encode_fixes_unread_left (kind : Q→K) (P : Program Q V A)
    (s : Seen Q K) (x : Tape Q K V) (a : Q)
    (hA : a∉((stopBeforeConflict kind s P).run (encoderGet kind s x)).1) :
    encode kind P s x (.inl a)=x (.inl a) := by
  induction P generalizing s x with
  | stop z => rfl
  | ask q cont ih =>
    cases hq : s (kind q) with
    | none =>
      have hG : encoderGet kind s x q=x (.inl q) := by simp [encoderGet,hq]
      simp only [stopBeforeConflict,hq,Program.run,hG,List.mem_cons,not_or] at hA
      have hTail : a∉((stopBeforeConflict kind (remember s (kind q) q) (cont (x (.inl q)))).run
          (encoderGet kind (remember s (kind q) q) (exchange q (kind q) x))).1 := by
        rw [encoderGet_register kind s x q hq]
        exact hA.2
      simpa only [encode,hq,exchange_other_left hA.1] using
        ih (x (.inl q)) _ (exchange q (kind q) x) hTail
    | some p =>
      by_cases hp : p=q
      · subst p
        have hG : encoderGet kind s x q=x (.inr (kind q)) := by simp [encoderGet,hq]
        simp only [stopBeforeConflict,hq,ite_true,Program.run,hG,List.mem_cons,not_or] at hA
        simpa only [encode,hq,ite_true] using ih (x (.inr (kind q))) s x hA.2
      · simp [encode,hq,hp]

theorem annotated_encode_fixes_unread (kind : Q→K) (P : AnnotatedProgram Q V E A)
    (x : Tape Q K V) (q : Q)
    (h : q∉(((P.stopWithMarkers kind (fun _=>none)).readProgram).run (fun a=>x (.inl a))).1) :
    encode kind P.queryProgram (fun _=>none) x (.inl q)=x (.inl q) := by
  rw [projected_readProgram_reads] at h
  have he := congrArg (fun U : Program Q V (A⊕(Q×Q)) => (U.run (fun a=>x (.inl a))).1)
    (stopped_queryProgram_exact kind (fun _=>none) P)
  rw [Eager.run_bind] at he
  simp only [Program.run,List.append_nil] at he
  rw [he] at h
  have hErase : eraseMarkers (fun _ => none : SeenMarkers Q K E) = (fun _ => none) := by
    funext k
    rfl
  rw [hErase] at h
  have hGet : encoderGet kind (fun _ => none) x = (fun a => x (.inl a)) := by
    funext a
    simp [encoderGet]
  apply encode_fixes_unread_left kind P.queryProgram (fun _=>none) x q
  rw [hGet]
  exact h

theorem annotated_stopped_full_encode_exact (kind : Q→K) (P : AnnotatedProgram Q V E A)
    (x : Tape Q K V) :
    let S := (P.stopWithMarkers kind (fun _=>none)).readProgram
    let enc := encode kind P.queryProgram (fun _=>none)
    S.run (fun q=>enc x (.inr (kind q)))=S.run (fun q=>x (.inl q)) := by
  intro S enc
  rw [←show encode kind S (fun _=>none) x=enc x from
    encode_stopped_markers_same kind P (fun _=>none) x]
  apply encode_run_eq_of_noConflict
  rw [show S=(P.stopWithMarkers kind (fun _=>none)).readProgram from rfl,projected_readProgram_reads]
  exact marked_stopped_reads_noConflict kind _ (fun _=>none) P

end JSP960.TrueFourCycle

