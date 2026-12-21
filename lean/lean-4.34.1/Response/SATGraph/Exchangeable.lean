module

public import Response.SATGraph.Sew
public import Response.SATGraph.Distinguish
@[expose] public section

/-!
# Reading the order of a conditional pairing

The random public record may include the entire pin transcript. Conditional
on the hidden state and requests, all compatible injections are equally
likely. Joint permutation invariance of the hidden-state/request law
suffices. No exchangeability of the posterior given the graph is assumed.
-/

open scoped Classical
open Equiv Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {A S J X W Y I : Type} {rev : A → A} {w : S → A} {a : J → A}

namespace Pairing

def ordered (P : Pairing rev w) (d : P.Order a) : J ↪ (S × S) where
  toFun j := (d.old (j,false),d.old (j,true))
  inj' _ _ e := congrArg Prod.fst (d.inj (congrArg Prod.fst e))

def arrange (P : Pairing rev w) (g : Perm J) (a : J → A) :
    P.Order a ≃ P.Order (a ∘ g) where
  toFun d := {
    old := fun z => d.old (g z.1,z.2)
    inj := d.inj.comp (Equiv.prodCongr g (Equiv.refl Bool)).injective
    unused := fun _ => d.unused _
    label := fun _ => d.label _ }
  invFun d := {
    old := fun z => d.old (g.symm z.1,z.2)
    inj := d.inj.comp (Equiv.prodCongr g.symm (Equiv.refl Bool)).injective
    unused := fun _ => d.unused _
    label := by intro z; rw [d.label]; simp [asks] }
  left_inv _ := Attachment.ext (by rintro ⟨j,b⟩; simp)
  right_inv _ := Attachment.ext (by rintro ⟨j,b⟩; simp)

theorem arrange_mean [Fintype J] [Fintype S] (g : Perm J)
    {u : J → A} {v : S → A} (hv : v = w) (hu : u = a ∘ g)
    [Nonempty ((blank rev w).Order a)] [Nonempty ((blank rev v).Order u)]
    (F : (J ↪ (S × S)) → ℝ) :
    avg (uniform ((blank rev w).Order a))
      (fun d => F (g.toEmbedding.trans ((blank rev w).ordered d))) =
      avg (uniform ((blank rev v).Order u)) (fun d => F ((blank rev v).ordered d)) := by
  subst v u
  let e := (blank rev w).arrange g a
  unfold avg
  rw [← Equiv.sum_comp e]
  simp only [uniform,card_congr e]
  rfl

end Pairing

def recorded (z : Y × (J ↪ X)) := (z.1,Set.range z.2)

variable [Fintype W] [Fintype J] [Fintype S] [Fintype Y] [Fintype X] [Fintype I]

omit [Fintype W] [Fintype S] [Fintype I] in
theorem listed_records (q : Probe.Law (Y × (J ↪ X)))
    (h : ∀ g : Perm J, ∀ F : Y × (J ↪ X) → ℝ,
      avg q (fun z => F (z.1,g.toEmbedding.trans z.2)) = avg q F) :
    Listed q recorded Prod.snd := by
  constructor
  · intro v w _ _ e j
    have eq : Set.range v.2 = Set.range w.2 := congrArg Prod.snd e
    change w.2 j ∈ Set.range v.2
    rw [eq]
    exact ⟨j,rfl⟩
  · intro g F
    have hr (z : Y × (J ↪ X)) : recorded (z.1,g.toEmbedding.trans z.2) = recorded z := by
      refine Prod.ext rfl ?_
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨g i,rfl⟩
      · rintro ⟨j,rfl⟩
        refine ⟨g.symm j,?_⟩
        change z.2 (g (g.symm j)) = _
        rw [g.apply_symm_apply]
    simpa only [hr] using h g (fun z => F (recorded z) z.2)

open Pairing

variable (q : Probe.Law W) (word : W → S → A) (ask : W → J → A) (seen : W → Y)
  [∀ w, Nonempty ((blank rev (word w)).Order (ask w))]

def orderLaw (rev : A → A)
    [∀ w, Nonempty ((blank rev (word w)).Order (ask w))] :
    Probe.Law (Y × (J ↪ (S × S))) :=
  mix q (fun w => push (uniform ((blank rev (word w)).Order (ask w)))
    (fun d => (seen w,(blank rev (word w)).ordered d)))

omit [Fintype X] [Fintype I] in
theorem order_listed (reindex : Perm J → Perm W)
    (hw : ∀ g w, word (reindex g w) = word w)
    (ha : ∀ g w, ask (reindex g w) = ask w ∘ g)
    (hs : ∀ g w, seen (reindex g w) = seen w)
    (hq : ∀ g w, q.w (reindex g w) = q.w w) :
    Listed (orderLaw q word ask seen rev) recorded Prod.snd := by
  apply listed_records
  intro g F
  simp only [orderLaw,avg_mix,avg_push]
  unfold avg
  conv_rhs => rw [← Equiv.sum_comp (reindex g)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [hq,hs]
  exact congrArg (q.w w * ·) (arrange_mean (rev := rev) g (hw g w) (ha g w)
    (fun d => F (seen w,d)))

end Response.SATGraph
