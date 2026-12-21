module

public import Response.SATGraph.ForgetOrder
public import Response.SATGraph.Deck
@[expose] public section

/-!
# Exact deck sampling by within-symbol permutations

The same random permutation can be used for all request counts. Each
individual graph is uniform on *physical* pairings of the given stock,
even when some requests have been truncated at the supply cap.
-/

open scoped Classical
open Equiv Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {S A B : Type} {w : S → B} {rev : B → B}

abbrev Shuffle (w : S → B) := {e : Perm S // ∀ x, w (e x) = w x}

namespace Shuffle

instance inhabited (w : S → B) : Nonempty (Shuffle w) :=
  ⟨⟨Equiv.refl _,fun _ => rfl⟩⟩

def undo (e : Shuffle w) : Shuffle w :=
  ⟨e.val.symm,fun x => by simpa using (e.property (e.val.symm x)).symm⟩

def thenDo (g : Shuffle w) : Equiv.Perm (Shuffle w) where
  toFun e := ⟨e.val.trans g.val,fun x => (g.property _).trans (e.property x)⟩
  invFun e := ⟨e.val.trans g.val.symm,fun x => ((undo g).property _).trans (e.property x)⟩
  left_inv e := Subtype.ext (by ext x; simp)
  right_inv e := Subtype.ext (by ext x; simp)

end Shuffle

namespace Pairing

def relabel (P : Pairing rev w) (g : Shuffle w) : Pairing rev w where
  adj x y := P.adj (g.val.symm x) (g.val.symm y)
  symm := P.symm
  loopless _ := P.loopless _
  unique h h' := g.val.symm.injective (P.unique h h')
  typed := by
    intro x y h
    have he := P.typed h
    change w ((Shuffle.undo g).val y) = rev (w ((Shuffle.undo g).val x)) at he
    rwa [(Shuffle.undo g).property y, (Shuffle.undo g).property x] at he

theorem relabel_adj (P : Pairing rev w) (g : Shuffle w) (x y : S) :
    (P.relabel g).adj (g.val x) (g.val y) ↔ P.adj x y := by simp [relabel]

theorem relabel_injective (g : Shuffle w) :
    Function.Injective (fun P : Pairing rev w => P.relabel g) := by
  intro P Q h
  apply Pairing.ext; intro x y
  change P.relabel g = Q.relabel g at h
  rw [← P.relabel_adj g,← Q.relabel_adj g,h]

theorem relabel_twice (P : Pairing rev w) (g e : Shuffle w) :
    P.relabel (Shuffle.thenDo g e) = (P.relabel e).relabel g := rfl

variable [Fintype S] [Fintype B]

omit [Fintype B] in
theorem relabel_stock (P : Pairing rev w) (g : Shuffle w) :
    (P.relabel g).stock = P.stock := by
  funext s
  apply Fintype.card_congr
  symm
  refine Equiv.subtypeEquiv g.val (fun x => ?_)
  simp only [g.property]
  have hh : P.Hole x ↔ (P.relabel g).Hole (g.val x) := by
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := g.val.surjective y
      exact fun u => h _ ((P.relabel_adj g x z).mp u)
    · exact fun h y hy => h _ ((P.relabel_adj g x y).mpr hy)
  rw [hh]

theorem transport (P Q : Pairing rev w) (hr : Function.Involutive rev)
    (h : P.stock = Q.stock) : ∃ g : Shuffle w, P.relabel g = Q := by
  obtain ⟨g,hw,hg⟩ := P.conjugate Q hr h
  refine ⟨⟨g,hw⟩,Pairing.ext fun x y => ?_⟩
  obtain ⟨u,rfl⟩ := g.surjective x
  obtain ⟨v,rfl⟩ := g.surjective y
  change (P.relabel ⟨g,hw⟩).adj ((⟨g,hw⟩ : Shuffle w).val u) ((⟨g,hw⟩ : Shuffle w).val v) ↔ _
  rw [relabel_adj,P.adj_iff,Q.adj_iff,← hg]
  simp only [g.injective.eq_iff,ne_eq]

omit [Fintype B] in
def shuffled (P : Pairing rev w) (g : Shuffle w) : Pool rev w P.stock :=
  ⟨P.relabel g,P.relabel_stock g⟩

theorem shuffle_fibres (P : Pairing rev w) (hr : Function.Involutive rev)
    (Q R : Pool rev w P.stock) :
    Nonempty ({e // P.shuffled e = Q} ≃ {e // P.shuffled e = R}) := by
  obtain ⟨g,hg⟩ := Q.val.transport R.val hr (Q.property.trans R.property.symm)
  refine ⟨Equiv.subtypeEquiv (Shuffle.thenDo g) (fun e => ?_)⟩
  rw [← Subtype.val_inj,← Subtype.val_inj]
  change P.relabel e = Q.val ↔ P.relabel (Shuffle.thenDo g e) = R.val
  rw [relabel_twice,← hg]
  exact (relabel_injective g).eq_iff.symm

instance poolOf (P : Pairing rev w) : Nonempty (Pool rev w P.stock) := ⟨⟨P,rfl⟩⟩

theorem shuffle_uniform (P : Pairing rev w) (hr : Function.Involutive rev)
    (f : Pairing rev w → ℝ) :
    avg (uniform (Shuffle w)) (fun e => f (P.relabel e)) =
      avg (uniform (Pool rev w P.stock)) (fun Q => f Q.val) :=
  uniform_quotient P.shuffled (P.shuffle_fibres hr) (fun Q => f Q.val)

end Pairing

namespace Deck
variable (D : Deck A S)

def shuffled (e : Shuffle w) : Deck A S :=
  ⟨D.cap,D.slot.trans e.val.toEmbedding⟩

theorem shuffled_paired (e : Shuffle w) (v : A → ℕ) (x y : S) :
    (D.shuffled e).paired v (e.val x) (e.val y) ↔ D.paired v x y := by
  change (∃ a i b, (i : Fin (D.cap a)).val < v a ∧ e.val (D.atRank a i b) = e.val x ∧
    e.val (D.atRank a i (!b)) = e.val y) ↔ _
  simp only [paired,e.val.injective.eq_iff]

theorem shuffled_compatible (e : Shuffle w) (h : D.Compatible rev w) :
    (D.shuffled e).Compatible rev w := by
  intro s i b
  change w (e.val (D.atRank s i (!b))) = rev (w (e.val (D.atRank s i b)))
  rw [e.property,e.property,h s i b]

theorem shuffled_deal (e : Shuffle w) (v : A → ℕ) (h : D.Compatible rev w) :
    (D.shuffled e).deal v (D.shuffled_compatible e h) = (D.deal v h).relabel e := by
  apply Pairing.ext; intro x y
  obtain ⟨x,rfl⟩ := e.val.surjective x
  obtain ⟨y,rfl⟩ := e.val.surjective y
  rw [Pairing.relabel_adj]
  exact D.shuffled_paired e v x y

theorem uniform_deal [Fintype S] [Fintype B] (v : A → ℕ) (h : D.Compatible rev w)
    (hr : Function.Involutive rev) (f : Pairing rev w → ℝ) :
    avg (uniform (Shuffle w)) (fun e => f ((D.shuffled e).deal v (D.shuffled_compatible e h))) =
      avg (uniform (Pairing.Pool rev w (D.deal v h).stock)) (fun Q => f Q.val) := by
  rw [← Pairing.shuffle_uniform _ hr]
  apply congrArg (avg _)
  funext e
  exact congrArg f (D.shuffled_deal e v h)

end Deck
end Response.SATGraph
