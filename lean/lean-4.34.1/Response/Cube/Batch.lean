module

public import Response.Cube.Chart
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t c : ℝ}
    {S : Sampling d} {s u : Station M X t B} {a : Chart X W n m} {A : Finset (Loc W m)}
    {j : Loc W m}

structure Batch (a : Chart X W n m) (s : Station M X t B) (S : Sampling d)
    (A : Finset (Loc W m)) where
  row : ∀ e : W, M.Row S e.val s.K
  done : ∀ j : Loc W m, a.dir j.1 j.2 ∈ (row j.1).done ↔ j ∈ A

namespace Batch
def start (a : Chart X W n m) (s : Station M X t B) (S : Sampling d) : Batch a s S ∅ :=
  ⟨fun _ => Book.start _ _ _ _ _,by simp [Book.start]⟩

def total (b : Batch a s S A) := ∑ e : W, (b.row e).total t

theorem start_cost (a : Chart X W n m) (s : Station M X t B) (S : Sampling d) :
    (start a s S).total = 0 := by simp [total,start,Book.total,Book.start]

def change (b : Batch a s S A) (h : s.After u)
    (r : M.Row S j.1.val u.K) (eq : r.done = insert (a.dir j.1 j.2) (b.row j.1).done) :
    Batch a u S (insert j A) where
  row := Function.update (fun e : W => M.widen (b.row e) h.sub) j.1 r
  done := by
    rcases j with ⟨e,i⟩
    rintro ⟨f,l⟩
    by_cases ef : f = e
    · subst f
      simp only [Function.update_self,eq,mem_insert,Prod.mk.injEq,true_and]
      rw [a.inj e |>.eq_iff]
      exact or_congr Iff.rfl (b.done (e,l))
    · simp only [Function.update_of_ne ef,mem_insert,Prod.mk.injEq,ef,false_and,false_or]
      exact b.done (f,l)

def other (b : Batch a s S A) (e : W) := ∑ f ∈ univ.erase e, (b.row f).total t

theorem split (b : Batch a s S A) (e : W) :
    b.total = b.other e + (b.row e).total t :=
  (sum_erase_add _ _ (mem_univ e)).symm

theorem cost (b : Batch a s S A) (h : s.After u)
    (r : M.Row S j.1.val u.K) (eq : r.done = insert (a.dir j.1 j.2) (b.row j.1).done) :
    (b.change (j:=j) h r eq).total = b.other j.1 + r.total t := by
  rw [split _ j.1]
  unfold other change
  simp only [Function.update_self]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro f hf
  rw [Function.update_of_ne (mem_erase.mp hf).1]
  rfl

theorem commit (b : Batch a s S A) (inside : ∀ e ∈ W, M.inside e)
    (prev : M.Ledger S t B g c) :
    M.Ledger S t B (g + W.card) (c + b.total) := by
  have claim (T : Finset W) : M.Ledger S t B (g + T.card) (c + ∑ e ∈ T, (b.row e).total t) := by
    induction T using Finset.induction_on with
    | empty => simpa using prev
    | @insert e T he ih =>
      rw [card_insert_of_notMem he,sum_insert he,← Nat.add_assoc,add_comm ((b.row e).total t),
        ← add_assoc]
      exact ih.add (b.row e) (inside _ e.property) s.base s.bound
  simpa [total] using claim univ

end Batch
end Response.Cube.Chart
