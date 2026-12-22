module

public import Response.Regular.Distribution
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

open SimpleGraph Equiv
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V : Type*} {d : ℕ}

def realizes (G : SimpleGraph V) (f : V × Fin d → V × Fin d) : Prop :=
  Function.Involutive f ∧
  (∀ v, Function.Injective fun i => (f (v,i)).1) ∧
  (∀ v w, G.Adj v w ↔ ∃ i, (f (v,i)).1 = w)

abbrev SocketsOver (G : SimpleGraph V) (d : ℕ) :=
  {f : V × Fin d → V × Fin d // realizes G f}

abbrev Labelling (G : SimpleGraph V) (d : ℕ) :=
  (v : V) → (Fin d ≃ G.neighborSet v)

variable {G : SimpleGraph V}

def assign (f : SocketsOver G d) (v : V) : Fin d ≃ G.neighborSet v :=
  Equiv.ofBijective
    (fun i => ⟨(f.val (v,i)).1, (f.property.2.2 v _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => f.property.2.1 v (congrArg Subtype.val h),by
      rintro ⟨w,hw⟩
      obtain ⟨i,hi⟩ := (f.property.2.2 v w).mp hw
      exact ⟨i,Subtype.ext hi⟩⟩

def swapSockets (L : Labelling G d) (x : V × Fin d) : V × Fin d :=
  let w := L x.1 x.2
  (w.val,(L w.val).symm ⟨x.1,(show G.Adj x.1 w.val from w.property).symm⟩)

theorem swap_back (L : Labelling G d) (x : V × Fin d) :
    swapSockets L (swapSockets L x) = x := by
  have aux (v : V) (i : Fin d) (w : V) (j : Fin d)
      (hv : (L v i).val = w) (hw : (L w j).val = v) : swapSockets L (w,j) = (v,i) := by
    subst v
    refine Prod.ext ?_ ?_
    · rfl
    apply (L (L w j).val).injective
    exact ((L _).apply_symm_apply _).trans (Subtype.ext hv.symm)
  exact aux x.1 x.2 (swapSockets L x).1 (swapSockets L x).2 rfl
    (congrArg Subtype.val ((L (L x.1 x.2).val).apply_symm_apply ⟨x.1,
      (show G.Adj x.1 (L x.1 x.2).val from (L x.1 x.2).property).symm⟩))

def matching (L : Labelling G d) : SocketsOver G d :=
  ⟨swapSockets L,swap_back L,fun v _ _ h => (L v).injective (Subtype.ext h),by
    intro v w
    constructor
    · intro h
      refine ⟨(L v).symm ⟨w,h⟩,?_⟩
      exact congrArg Subtype.val ((L v).apply_symm_apply ⟨w,h⟩)
    · rintro ⟨i,hi⟩
      subst w
      exact (L v i).property⟩

theorem unique_matching {f g : SocketsOver G d} (eq : ∀ x, (f.val x).1 = (g.val x).1) :
    f = g := by
  apply Subtype.ext
  funext x
  have e := eq x
  apply Prod.ext e
  apply f.property.2.1 (f.val x).1
  change (f.val ((f.val x).1,(f.val x).2)).1 = (f.val ((f.val x).1,(g.val x).2)).1
  rw [Prod.mk.eta, f.property.1 x, e,Prod.mk.eta,eq (g.val x),g.property.1 x]

def socketEquiv (G : SimpleGraph V) (d : ℕ) : SocketsOver G d ≃ Labelling G d where
  toFun := assign
  invFun := matching
  left_inv f := unique_matching fun _ => rfl
  right_inv L := by
    funext v
    exact Equiv.ext fun i => Subtype.ext rfl

variable [Fintype V]

theorem regular_of_realizes (f : SocketsOver G d) : G.IsRegularOfDegree d := by
  intro v
  rw [← card_neighborSet_eq_degree,← Fintype.card_congr (assign f v), Fintype.card_fin]

theorem socket_card [DecidableEq V] (h : G.IsRegularOfDegree d) :
    Fintype.card (SocketsOver G d) = d.factorial ^ Fintype.card V := by
  rw [Fintype.card_congr (socketEquiv G d)]
  unfold Labelling
  rw [Fintype.card_pi]
  have eq (v : V) : Fintype.card (Fin d ≃ G.neighborSet v) = d.factorial := by
    let e := Fintype.equivOfCardEq (show Fintype.card (G.neighborSet v) = Fintype.card (Fin d)
      by rw [card_neighborSet_eq_degree,h.degree_eq,Fintype.card_fin])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin d)) e)]
    exact (Fintype.card_perm (α := Fin d)).trans (by simp)
  simp [eq]


theorem projection_law {n d : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    (∑ G : SimpleGraph (Fin n), (Fintype.card (SocketsOver G d) : ℝ) * f G) =
      (d.factorial ^ n : ℕ) * (∑ G ∈ sample d n, f G) := by
  unfold sample
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  by_cases reg : H.IsRegularOfDegree d
  · have e := socket_card reg
    rw [Fintype.card_fin] at e
    rw [ite_eq_left reg]
    exact congrArg (fun i : ℕ => (i:ℝ) * f H) e
  · have empty : IsEmpty (SocketsOver H d) :=
      ⟨fun p => reg (regular_of_realizes p)⟩
    rw [Fintype.card_eq_zero_iff.mpr empty,ite_eq_right reg]
    simp

end Response.Regular
