module

public import Response.SATGraph.SideLaw
@[expose] public section

/-!
# Unnaming one whole iid block

The role may be any one of the blocks in the larger sample. The old
positions are relabelled by swapping the chosen block into slot zero.
The pin addresses on the fixed ambient space are transported by a single
deterministic permutation, not resampled using the hidden word.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Slate

variable {X Y D J I : Type} {n t : ℕ}


def shift (i : Fin (n+1)) := Equiv.swap (0 : Fin (n+1)) i

def skip (i : Fin (n+1)) (j : Fin n) := shift i j.succ

def take (i : Fin (n+1)) (w : Fin (n+1) → X) : Fin n → X := fun j => w (skip i j)

def expand (i : Fin (n+1)) (x : X) (w : Fin n → X) : Fin (n+1) → X :=
  (Fin.cons (α := fun _ => X) x w) ∘ (shift i).symm

@[simp] theorem head (i : Fin (n+1)) (x : X) (w : Fin n → X) : expand i x w i = x := by
  simp [expand,shift]

@[simp] theorem tail (i : Fin (n+1)) (x : X) (w : Fin n → X) (j : Fin n) :
    expand i x w (skip i j) = w j := by simp [expand,skip]

theorem split_at (i : Fin (n+1)) (k : Fin (n+1)) :
    k = i ∨ ∃ j, k = skip i j := by
  obtain ⟨k,rfl⟩ := (shift i).surjective k
  cases k using Fin.cases with
  | zero => exact Or.inl (by simp [shift])
  | succ j => exact Or.inr ⟨j,rfl⟩

theorem skip_ne (i : Fin (n+1)) (j : Fin n) : skip i j ≠ i := by
  have h : shift i 0 = i := by simp [shift]
  exact fun e => (Fin.succ_ne_zero j) ((shift i).injective (e.trans h.symm))

theorem skip_inj (i : Fin (n+1)) : Function.Injective (skip i) :=
  (shift i).injective.comp (Fin.succ_injective n)

theorem restore (i : Fin (n+1)) (w : Fin (n+1) → X) : expand i (w i) (take i w) = w := by
  funext k
  rcases split_at i k with rfl | ⟨j,rfl⟩
  · exact head _ _ _
  · exact tail _ _ _ _

variable [Fintype X] [Fintype J]

theorem fresh_iid (q : Probe.Law X) (i : Fin (n+1)) (F : (Fin n → X) → X → ℝ) :
    avg (iid q (Fin (n+1))) (fun w => F (take i w) (w i)) =
      avg (iid q (Fin n)) fun w => avg q (F w) := by
  rw [iid_reindex (shift i),iid_cons,Probe.swap]
  apply congrArg (avg _)
  funext w
  apply congrArg (avg q)
  funext x
  change F (take i (expand i x w)) (expand i x w i) = _
  rw [head,show take i (expand i x w) = w from funext (tail _ _ _)]

theorem rename_uniform [Nonempty J] (e : Equiv.Perm J) (F : J → ℝ) :
    avg (uniform J) (fun x => F (e x)) = avg (uniform J) F := by
  unfold avg
  rw [← Equiv.sum_comp e (fun x => (uniform J).w x * F x)]
  rfl

def slice (ρ : Fin (n+1) → Equiv.Perm J)
    (w : (Fin (n+1) → X) × (Fin t → J)) (i : Fin (n+1)) :=
  (take i w.1, (ρ i).symm ∘ w.2)

theorem cut_iid (q : Probe.Law X) [Nonempty J] (ρ : Fin (n+1) → Equiv.Perm J)
    (t : ℕ) (i : Fin (n+1)) :
    push (cross (iid q (Fin (n+1))) (iid (uniform J) (Fin t)))
      (fun w => (slice ρ w i,w.1 i)) =
    cross (cross (iid q (Fin n)) (iid (uniform J) (Fin t))) q := by
  apply law_ext
  intro F
  simp only [avg_push,cross,avg_joint,slice,← uniform_iid]
  have hs (v : Fin (n+1) → X) :=
    rename_uniform (Equiv.arrowCongr (Equiv.refl (Fin t)) (ρ i).symm)
      (fun j => F ((take i v,j),v i))
  refine Eq.trans (congrArg (avg (iid q (Fin (n+1)))) (funext hs)) ?_
  rw [fresh_iid q i (fun y x => avg (uniform (Fin t → J)) fun u => F ((y,u),x))]
  apply congrArg (avg _)
  funext w
  exact Probe.swap _ _ (fun x v => F ((w,v),x))

theorem cross_first {A : Type} [Fintype A] (q : Probe.Law X) (p : Probe.Law A) :
    push (cross q p) Prod.fst = q := by
  apply law_ext
  intro F
  simp only [avg_push,cross,avg_joint,avg_const]

theorem cross_second {A : Type} [Fintype A] (q : Probe.Law X) (p : Probe.Law A) :
    push (cross q p) Prod.snd = p := by
  apply law_ext
  intro F
  simp only [avg_push,cross,avg_joint,avg_const]

end Response.SATGraph.Slate
