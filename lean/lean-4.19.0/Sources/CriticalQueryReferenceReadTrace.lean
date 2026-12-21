module

public import CriticalQueryReferenceFirstHit
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset

variable {V E State : Type*} [DecidableEq V]
def AnchoredExposure.readTrace (F : AnchoredExposure V E State) (x : E→Bool) :
    ℕ→State→List (E×Bool)
  | 0,_ => []
  | n+1,s =>
    let tail := F.readTrace x n (F.next x s)
    (F.query s).elim tail (fun e => (e,x e)::tail)

theorem AnchoredExposure.trace_sound (F : AnchoredExposure V E State) (x : E→Bool)
    (n : ℕ) (s : State) (e : E) (b : Bool) (h : (e,b)∈F.readTrace x n s) :
    x e=b := by
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace] at h
  | succ n ih =>
    cases hq : F.query s with
    | none =>
      simp only [AnchoredExposure.readTrace,hq,Option.elim] at h
      exact ih (F.next x s) h
    | some j =>
      simp only [AnchoredExposure.readTrace,hq,Option.elim,List.mem_cons] at h
      rcases h with h|h
      · cases h
        rfl
      · exact ih (F.next x s) h

theorem AnchoredExposure.trace_congr (F : AnchoredExposure V E State) (x y : E→Bool)
    (n : ℕ) (s : State)
    (h : ∀ e b,(e,b)∈F.readTrace x n s→y e=b) :
    F.readTrace y n s=F.readTrace x n s ∧ F.run y n s=F.run x n s := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases hq : F.query s with
    | none =>
      have hNext : F.next y s=F.next x s := by simp [AnchoredExposure.next,hq]
      have hz := ih (F.next x s) (by intro e b h'; exact h e b (by simpa [AnchoredExposure.readTrace,hq] using h'))
      simpa only [AnchoredExposure.readTrace,AnchoredExposure.run,hq,Option.elim,hNext] using hz
    | some j =>
      have he : y j=x j := h _ _ (by simp [AnchoredExposure.readTrace,hq])
      have hNext : F.next y s=F.next x s := by simp [AnchoredExposure.next,hq,he]
      have hz := ih (F.next x s) (by
        intro e b h'
        exact h e b (by simp only [AnchoredExposure.readTrace,hq,Option.elim,List.mem_cons]; exact Or.inr h'))
      simp only [AnchoredExposure.readTrace,AnchoredExposure.run,hq,Option.elim,he,hNext,hz.1,hz.2,and_self]

theorem AnchoredExposure.trace_fiber_iff (F : AnchoredExposure V E State) (x y : E→Bool)
    (n : ℕ) (s : State) :
    F.readTrace y n s=F.readTrace x n s ↔
      ∀ e b,(e,b)∈F.readTrace x n s→y e=b := by
  constructor
  · intro h e b he
    exact F.trace_sound y n s e b (h.symm ▸ he)
  · intro h
    exact (F.trace_congr x y n s h).1

theorem AnchoredExposure.trace_reads_attached (F : AnchoredExposure V E State) (x : E→Bool)
    (n : ℕ) (s : State) (e : E) (b : Bool) (h : (e,b)∈F.readTrace x n s) :
    ¬Disjoint (F.vertices e) (F.discovered (F.run x n s)) := by
  induction n generalizing s with
  | zero => simp [AnchoredExposure.readTrace] at h
  | succ n ih =>
    cases hq : F.query s with
    | none =>
      simp only [AnchoredExposure.readTrace,hq,Option.elim] at h
      exact ih (F.next x s) h
    | some j =>
      simp only [AnchoredExposure.readTrace,hq,Option.elim,List.mem_cons] at h
      rcases h with h|h
      · have he : e=j := congrArg Prod.fst h
        subst e
        exact fun H => F.anchored s j hq (H.mono_right (F.discovered_mono x _ s))
      · exact ih (F.next x s) h

end JSP960.CriticalQuery.Reference
