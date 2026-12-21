module

public import Response.Regular.Proposal
public import Response.Regular.LostSupport
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C U : Type} {d : ℕ}

def sockL (e : Proposal U d) : U × Fin d := (e.2.1,e.2.2.2.1)
def sockR (e : Proposal U d) : U × Fin d := (e.2.2.1,e.2.2.2.2)

def selectSlot (G : Net S V) (m : S → Option C) (f : U × Fin d → S)
    (b : U → C) (p : U × Fin d) := m (G.rev (f p)) = some (b p.1)

structure SupportData (G : Net S V) (m : S → Option C) (h : V → Option C)
    (u : U → V) (f : U × Fin d → S) (a b : U → C) : Prop where
  valid : G.Valid m h
  centres : ∀ v, h (u v) = some (a v)
  diff : ∀ v, b v ≠ a v
  src : ∀ p, G.src (f p) = u p.1
  inj : Function.Injective f
  full : ∀ v i, G.src i = u v → ∃ j, f (v,j) = i
  inside : ∀ p, selectSlot G m f b p → ∃ q, G.rev (f p) = f q

namespace SupportData
variable {G : Net S V} {m : S → Option C} {h : V → Option C}
    {u : U → V} {f : U × Fin d → S} {a b : U → C} (D : SupportData G m h u f a b)
include D

theorem reaches {p q : U × Fin d} (hp : selectSlot G m f b p) (e : G.rev (f p) = f q) :
    a q.1 = b p.1 := by
  have n := D.valid.sent hp
  rw [e,D.src,D.centres] at n
  exact Option.some.inj n

theorem first (v : U) : ∃ j, selectSlot G m f b (v,j) := by
  by_contra! bad
  apply D.diff v
  refine ((D.valid.centre _ _).mp (D.centres v) _).mp ?_
  intro i hi e
  obtain ⟨j,hj⟩ := D.full v (G.rev i) hi
  apply bad j
  unfold selectSlot
  rw [hj,G.turn]
  exact e

theorem again {p : U × Fin d} (hp : selectSlot G m f b p)
    (hm : m (f p) = some (a p.1)) :
    ∃ j, selectSlot G m f b (p.1,j) ∧ j ≠ p.2 := by
  obtain ⟨i,hi,ne,he⟩ := ((D.valid.send_iff _ _).mp hm).2 _ hp
  obtain ⟨j,hj⟩ := D.full p.1 (G.rev i) (hi.trans (D.src p))
  refine ⟨j,?_,?_⟩
  · unfold selectSlot
    rw [hj,G.turn]
    exact he
  · intro e
    rw [e,Prod.mk.eta] at hj
    exact ne (by rw [hj,G.turn])

end SupportData
end Response.Regular
open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C U : Type} {d : ℕ} [LinearOrder C] [Fintype U]

def recorded (G : Net S V) (m : S → Option C) (f : U × Fin d → S)
    (a b : U → C) : Finset (Proposal U d) :=
  (options a b d).filter fun e =>
    selectSlot G m f b (sockL e) ∧ G.rev (f (sockL e)) = f (sockR e) ∧
    (e.1 = true ↔ selectSlot G m f b (sockR e)) ∧
    (e.1 = true → a (sockL e).1 < a (sockR e).1)

namespace SupportData
variable {G : Net S V} {m : S → Option C} {h : V → Option C}
    {u : U → V} {f : U × Fin d → S} {a b : U → C} (D : SupportData G m h u f a b)
include D

theorem appears {p : U × Fin d} (hp : selectSlot G m f b p) :
    ∃ e ∈ recorded G m f a b, sockL e = p ∨ (e.1 = true ∧ sockR e = p) := by
  obtain ⟨q,hq⟩ := D.inside p hp
  have pq := D.reaches hp hq
  by_cases hq' : selectSlot G m f b q
  · have e : G.rev (f q) = f p := by rw [← hq,G.turn]
    have qp := D.reaches hq' e
    rcases lt_or_gt_of_ne (show a p.1 ≠ a q.1 by rw [pq]; exact (D.diff _).symm) with l|l
    · refine ⟨(true,p.1,q.1,p.2,q.2),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,pq,fun _ => qp⟩,hp,hq,iff_of_true rfl hq',fun _ => l⟩,Or.inl rfl⟩
    · refine ⟨(true,q.1,p.1,q.2,p.2),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,qp,fun _ => pq⟩,hq',e,iff_of_true rfl hp,fun _ => l⟩,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨(false,p.1,q.1,p.2,q.2),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,pq,by simp⟩,hp,hq,iff_of_false (by simp) hq',by simp⟩,Or.inl rfl⟩

end SupportData
end Response.Regular
