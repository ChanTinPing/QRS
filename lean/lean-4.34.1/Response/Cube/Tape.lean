module

public import Response.Cube.Batch
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t c : ℝ}
    {s u v : Station M X t B} {a : Chart X W (n+1) m} {A : Finset (Loc W m)}
    {j : Loc W m} {E : Ideal.Experiment X} {R : Multiset (Bundle X)}

inductive Tape (a : Chart X W (n+1) m) (s : Station M X t B) :
    Station M X t B → Finset (Loc W m) → Prop
  | start : Tape a s s ∅
  | step {u v : Station M X t B} {A : Finset (Loc W m)} {j : Loc W m}
      {f : kids (a.event j) ≃ Fin 3}
      (prev : Tape a s u A) (new : j ∉ A)
      (test : Station.Deal u v (a.event j).1 (a.event j).2 (a.slot j) f) :
      Tape a s v (insert j A)

theorem Tape.after (h : Tape a s u A) : s.After u := by
  induction h with
  | start => exact Station.After.refl _
  | step _ _ h ih => exact ih.trans h.toAfter

theorem Tape.keep (h : Tape a s u A) (q : EventSlot d) (p : s.pending q)
    (free : ∀ i ∈ A, a.event i ≠ q) : u.pending q := by
  induction h with
  | start => exact p
  | step _ _ h ih =>
    simp only [forall_mem_insert] at free
    exact h.keep q (ih free.2) (Ne.symm free.1)

theorem Tape.next (h : Tape a s u A) (fit : a.Fits s) (new : j ∉ A) :
    u.pending (a.event j) :=
  h.keep _ (fit.openRows j) (fun _ hi eq => new ((a.event_inj eq) ▸ hi))

def inventory (a : Chart X W (n+1) m) (A : Finset (Loc W m)) (R : Multiset (Bundle X)) :=
  a.need (univ \ A) + a.left A + R

theorem batch_step (ht : 0 < t) (hu : t < 1)
    (fit : a.Fits s) (tape : Tape a s u A) (new : j ∉ A)
    (room : u.K.card+3 ≤ M.base.card+B)
    (sup : u.Stock (a.inventory A R)) (b : Batch a u (samplingAt d ht hu) A)
    (next : ∀ v, Tape a s v (insert j A) → v.Stock (a.inventory (insert j A) R) →
      ∀ b' : Batch a v (samplingAt d ht hu) (insert j A),
      v.run E (samplingAt d ht hu) (c+b'.total)) :
    u.run E (samplingAt d ht hu) (c+b.total) := by
  let rest := a.need (univ \ insert j A) + a.left A + R
  have eq : a.inventory A R = Station.item (a.slot j) + rest := by
    have diff : univ \ A = insert j (univ \ insert j A) := by
      ext i
      by_cases e : i = j
      · simp [e,new]
      · simp [e]
    unfold inventory rest need
    rw [diff,sum_insert (by simp)]
    ac_rfl
  rw [eq] at sup
  rw [b.split j.1,← add_assoc]
  apply Station.drawSlot (q:=a.slot j) ht hu (tape.next fit new) room sup (b.row j.1)
    (fun h => new ((b.done j).mp h))
  intro v f step av r hr
  have inv : v.Stock (a.inventory (insert j A) R) := by
    have e : a.inventory (insert j A) R = Station.below (a.slot j) + rest := by
      unfold inventory rest left
      rw [sum_insert new]
      ac_rfl
    rw [e]; exact av
  have h := next v (.step tape new step) inv (b.change (j:=j) step.toAfter r hr)
  rw [Batch.cost,← add_assoc] at h
  exact h

end Response.Cube.Chart
