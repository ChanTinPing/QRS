module

public import Response.SATGraph.Packet
public import Response.SATGraph.Exchangeable
@[expose] public section

/-!
# Observable coordinates for growing and repairing a physical graph

The decoder acts on uncoloured incidence, not on requests. In a
bipartite pool the order of the sides of the exposed slots is public.
Only the letter within each side is hidden.
-/

open scoped Classical
open Sum Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

abbrev Graph (S : Type) := S → S → Prop

variable {S J K A : Type}

namespace Graph

def grow (G : Graph S) (f : K → S) : Graph (S ⊕ K)
  | inl x,inl y => G x y
  | inl x,inr j => f j = x
  | inr j,inl x => f j = x
  | inr _,inr _ => False

def old (G : Graph (S ⊕ K)) : Graph S := fun x y => G (inl x) (inl y)

theorem old_grow (G : Graph S) (f : K → S) : old (grow G f) = G := rfl

theorem grow_injective (G : Graph S) : Function.Injective (grow (K := K) G) := by
  intro f g h
  funext j
  have e : grow G f (inr j) (inl (f j)) := rfl
  rw [h] at e
  exact Eq.symm e

def stitch (e : (J × Bool) ≃ K) (G : Graph S) (f : K → S) :
    Graph S × (J → S × S) :=
  (fun x y => G x y ∨ ∃ j b, f (e (j,b)) = x ∧ f (e (j,!b)) = y,
   fun j => (f (e (j,false)), f (e (j,true))))

theorem stitch_injective (e : (J × Bool) ≃ K) (G : Graph S) :
    Function.Injective (stitch e G) := by
  intro f g h
  funext z
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective z
  cases b
  · exact congrArg (fun z => (z.2 j).1) h
  · exact congrArg (fun z => (z.2 j).2) h

def remove (h : Graph S × (J → S × S)) : Graph S :=
  fun x y => h.1 x y ∧ ∀ j, (h.2 j).1 ≠ x ∧ (h.2 j).2 ≠ x

theorem remove_stitch (e : (J × Bool) ≃ K) (G : Graph S) (f : K → S)
    (hu : ∀ z y, ¬ G (f z) y) :
    remove (stitch e G f) = G := by
  funext x y
  apply propext
  constructor
  · rintro ⟨h|⟨j,b,rfl,_⟩,hx⟩
    · exact h
    · cases b
      · exact False.elim ((hx j).1 rfl)
      · exact False.elim ((hx j).2 rfl)
  · intro h
    refine ⟨Or.inl h,fun j => ⟨fun u => hu (e (j,false)) y ?_,fun u => hu (e (j,true)) y ?_⟩⟩
    · change f (e (j,false)) = x at u; rwa [u]
    · change f (e (j,true)) = x at u; rwa [u]

end Graph

namespace Pairing
variable {rev : A → A} {w : S → A} {v : K → A}
  (P : Pairing rev w) (hr : Function.Involutive rev)

theorem grow_eq (d : Attachment P v) :
    Graph.grow P.adj d.old = (P.attach d hr).adj := by
  funext x y
  cases x <;> cases y <;> rfl

def recode (e : (J × Bool) ≃ K) (a : J → A) :
    P.Order a ≃ Attachment P (asks rev a ∘ e.symm) where
  toFun d := {
    old := d.old ∘ e.symm
    inj := d.inj.comp e.symm.injective
    unused := fun z => d.unused (e.symm z)
    label := fun z => d.label (e.symm z) }
  invFun d := {
    old := d.old ∘ e
    inj := d.inj.comp e.injective
    unused := fun z => d.unused (e z)
    label := by intro z; simp only [Function.comp_apply,d.label,e.symm_apply_apply] }
  left_inv _ := Attachment.ext (by intro z; simp)
  right_inv _ := Attachment.ext (by intro z; simp)

theorem stitch_eq (e : (J × Bool) ≃ K) (a : J → A) (d : P.Order a) :
    Graph.stitch e P.adj ((P.recode e a d).old) =
      ((P.sew d hr).adj,(P.ordered d : J → S × S)) := by
  simp only [Graph.stitch,recode,Equiv.coe_fn_mk,Function.comp_apply,e.symm_apply_apply]
  rfl

theorem mean_stitch [Fintype J] [Fintype S] [Fintype K]
    (e : (J × Bool) ≃ K) (a : J → A)
    [Nonempty (P.Order a)] [Nonempty (Attachment P (asks rev a ∘ e.symm))]
    (f : Graph S × (J → S × S) → ℝ) :
    avg (uniform (Attachment P (asks rev a ∘ e.symm)))
      (fun d => f (Graph.stitch e P.adj d.old)) =
    avg (uniform (P.Order a)) (fun d => f ((P.sew d hr).adj,(P.ordered d : J → S × S))) := by
  unfold avg
  rw [← Equiv.sum_comp (P.recode e a)]
  simp only [uniform,card_congr (P.recode e a),P.stitch_eq hr e a]

end Pairing

end Response.SATGraph
