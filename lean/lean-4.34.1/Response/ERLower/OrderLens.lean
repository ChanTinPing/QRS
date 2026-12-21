module

public import Response.ERLower.BlankRepair
@[expose] public section

/-! Physical flips and permutations act on the ordered requests;
the real unordered matching is unchanged, including in a
self-reversing request class. -/
open scoped Classical
open Equiv Finset Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {A S I J : Type} {rev : A → A} {tag : S → A}
  {a : I → A} {b : J → A}

def switchEnd {U : Type} (z : U × Bool) : U × Bool := (z.1,!z.2)

structure OrderLens (rev : A → A) (a : I → A) (b : J → A) where
  slots : J × Bool ≃ I × Bool
  letters : ∀ z, asks rev a (slots z)=asks rev b z
  opposite : ∀ z, slots (switchEnd z)=switchEnd (slots z)

namespace OrderLens

variable (L : OrderLens rev a b) (P : Pairing rev tag)

def apply (d : P.Order a) : P.Order b where
  old := d.old ∘ L.slots
  inj := d.inj.comp L.slots.injective
  unused z y := d.unused (L.slots z) y
  label z := (d.label (L.slots z)).trans (congrArg rev (L.letters z))

def inv (d : P.Order b) : P.Order a where
  old := d.old ∘ L.slots.symm
  inj := d.inj.comp L.slots.symm.injective
  unused z y := d.unused (L.slots.symm z) y
  label z := (d.label (L.slots.symm z)).trans (congrArg rev
    (by simpa only [L.slots.apply_symm_apply] using (L.letters (L.slots.symm z)).symm))

def commute : P.Order a ≃ P.Order b where
  toFun := L.apply P
  invFun := L.inv P
  left_inv _ := Attachment.ext (by intro z; simp [apply,inv])
  right_inv _ := Attachment.ext (by intro z; simp [apply,inv])

theorem sew_stays (d : P.Order a) (hr : Function.Involutive rev) :
    P.sew (L.apply P d) hr=P.sew d hr := by
  apply Pairing.ext
  intro x y
  change (P.adj x y ∨ ∃ j u, d.old (L.slots (j,u))=x ∧
      d.old (L.slots (switchEnd (j,u)))=y) ↔
    (P.adj x y ∨ ∃ i u,d.old (i,u)=x ∧ d.old (switchEnd (i,u))=y)
  constructor
  · rintro (h|⟨j,u,hx,hy⟩)
    · exact Or.inl h
    · rw [L.opposite] at hy
      exact Or.inr ⟨_,_,hx,hy⟩
  · rintro (h|⟨i,u,hx,hy⟩)
    · exact Or.inl h
    · obtain ⟨⟨j,c⟩,hj⟩ := L.slots.surjective (i,u)
      exact Or.inr ⟨j,c,by rwa [hj],by rwa [L.opposite,hj]⟩

include L in
theorem avg_same [Fintype S] [Fintype I] [Fintype J]
    [Nonempty (P.Order a)] [Nonempty (P.Order b)]
    (hr : Function.Involutive rev) (f : Pairing rev tag → ℝ) :
    avg (uniform (P.Order b)) (fun d => f (P.sew d hr)) =
      avg (uniform (P.Order a)) (fun d => f (P.sew d hr)) := by
  unfold avg
  rw [← Equiv.sum_comp (L.commute P)]
  simp only [uniform,← card_congr (L.commute P)]
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun z => _ * f z) (L.sew_stays P d hr)

include L in
theorem same_demand [Fintype I] [Fintype J] (c : A) :
    demand rev (asks rev a) c=demand rev (asks rev b) c := by
  symm
  apply card_congr
  refine Equiv.subtypeEquiv L.slots (fun z => ?_)
  change rev (asks rev b z)=c ↔ rev (asks rev a (L.slots z))=c
  rw [L.letters]

end OrderLens

def flipLabel (a : I → A) (f : I → Bool) (j : I) : A :=
  if f j then rev (a j) else a j

def flipEnds (f : I → Bool) : Perm (I × Bool) where
  toFun z := (z.1,if f z.1 then !z.2 else z.2)
  invFun z := (z.1,if f z.1 then !z.2 else z.2)
  left_inv := by rintro ⟨j,b⟩; cases h : f j <;> cases b <;> simp [h]
  right_inv := by rintro ⟨j,b⟩; cases h : f j <;> cases b <;> simp [h]

def flipLens (a : I → A) (f : I → Bool) (hr : Function.Involutive rev) :
    OrderLens rev a (flipLabel (rev:=rev) a f) where
  slots := flipEnds f
  letters := by
    rintro ⟨j,b⟩
    cases h : f j <;> cases b <;> simp [flipEnds,flipLabel,asks,h,hr (a j)]
  opposite := by
    rintro ⟨j,b⟩
    cases h : f j <;> cases b <;> simp [flipEnds,switchEnd,h]

def reindexLens (a : I → A) (q : J ≃ I) :
    OrderLens rev a (a ∘ q) where
  slots := Equiv.prodCongr q (Equiv.refl Bool)
  letters := by rintro ⟨j,b⟩; rfl
  opposite := by rintro ⟨j,b⟩; rfl

end Response.ERLower

#print axioms Response.ERLower.OrderLens.sew_stays
#print axioms Response.ERLower.OrderLens.avg_same

#print axioms Response.ERLower.OrderLens.same_demand
