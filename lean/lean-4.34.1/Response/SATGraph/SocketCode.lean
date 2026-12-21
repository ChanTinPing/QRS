module

public import Response.SATGraph.ShortOrder
public import Response.SATGraph.OrderedPool
@[expose] public section

/-!
# Reindexing an added block and all public pin bits

For every location of the distinguished block we return to the same
physical coordinates before comparing the two laws. This operation
never permutes the observed type data independently of the sockets.
-/

open scoped Classical
open Sum Fintype Finset Response.Observation Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {A C S Z J : Type} {rev : A → A} {w : S → A} {v : Z → A}

abbrev Record (S J : Type) := ((S × S) ⊕ J) → Bool

namespace Pairing

def move (e : S ≃ Z) (hw : ∀ x, v (e x) = w x) (P : Pairing rev w) : Pairing rev v where
  adj x y := P.adj (e.symm x) (e.symm y)
  symm := P.symm
  loopless _ := P.loopless _
  unique h h' := e.symm.injective (P.unique h h')
  typed := by
    intro x y h
    have ht := P.typed h
    rwa [← hw,← hw,e.apply_symm_apply,e.apply_symm_apply] at ht

theorem mov_adj (e : S ≃ Z) (hw : ∀ x, v (e x) = w x) (P : Pairing rev w) (x y : S) :
    (move e hw P).adj (e x) (e y) ↔ P.adj x y := by simp [move]

variable [Fintype S] [Fintype Z]

theorem mov_stock (e : S ≃ Z) (hw : ∀ x, v (e x) = w x) (P : Pairing rev w) :
    (move e hw P).stock = P.stock := by
  funext s
  symm
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  rw [hw]
  have hh : P.Hole x ↔ (move e hw P).Hole (e x) := by
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := e.surjective y
      exact fun u => h _ ((mov_adj e hw P x z).mp u)
    · exact fun h y hy => h _ ((mov_adj e hw P x y).mpr hy)
  rw [hh]

def movePool (e : S ≃ Z) (hw : ∀ x, v (e x) = w x) (k : A → ℕ) :
    Pool rev w k ≃ Pool rev v k where
  toFun P := ⟨move e hw P.val,(mov_stock e hw P.val).trans P.property⟩
  invFun Q := by
    have hv (z : Z) : w (e.symm z) = v z := by rw [← hw,e.apply_symm_apply]
    exact ⟨move e.symm hv Q.val,(mov_stock e.symm hv Q.val).trans Q.property⟩
  left_inv P := by
    apply Subtype.ext; apply Pairing.ext
    intro x y
    simp [move]
  right_inv P := by
    apply Subtype.ext; apply Pairing.ext
    intro x y
    simp [move]

def showBits (j : J → Bool) (P : Pairing rev w) : Record S J :=
  Sum.elim P.incidence j

omit [Fintype Z] in
theorem bit_cost [Fintype J] (j : J → Bool) (P Q : Pairing rev w) (c : ℝ) :
    distance id c (showBits j P) (showBits j Q) = distance id c P.incidence Q.incidence := by
  unfold distance
  rw [Fintype.sum_sum_type]
  simp [showBits,Observation.charge]
  rfl

theorem move_cost (e : S ≃ Z) (hw : ∀ x, v (e x) = w x) (P Q : Pairing rev w) (c : ℝ) :
    distance id c (move e hw P).incidence (move e hw Q).incidence =
    distance id c P.incidence Q.incidence := by
  unfold distance
  rw [← Equiv.sum_comp (Equiv.prodCongr e e)]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  simp [incidence,mov_adj]

end Pairing

namespace Deck

variable [Fintype S] [Fintype A] [Fintype C] [Fintype J]
    (D : Deck C S) (hc : D.Compatible rev w) (hr : Function.Involutive rev) (j : J → Bool)

/-- The observation kernel includes the full public metadata. -/
def output (v : Counts C) : Probe.Law (Record S J) :=
  push (uniform (Pairing.Pool rev w (D.deal v hc).stock)) (fun P => P.val.showBits j)

include hr in
omit [Fintype C] in
theorem output_mean (v : Counts C) (f : Record S J → ℝ) :
    avg (D.output hc j v) f =
      avg (uniform (Shuffle w)) (fun g => f ((D.shuffled g).record j v)) := by
  rw [output,avg_push]
  exact (D.uniform_deal v hc hr (fun P => f (P.showBits j))).symm

include hr in
omit [Fintype C] in
theorem output_cost [DecidableEq C] {c : ℝ} (hn : 0 ≤ c) (a o : C) (v : Counts C) :
    ShortOrder id c (D.output hc j (v+unit a)) (D.output hc j (v+unit o)) (4*c) := by
  intro F hf
  rw [D.output_mean hc hr,D.output_mean hc hr]
  have h (g : Shuffle w) : F ((D.shuffled g).record j (v+unit a)) ≤
      F ((D.shuffled g).record j (v+unit o)) + 4*c :=
    (hf _ _).trans (add_le_add le_rfl ((D.shuffled g).record_cost j v a o hn))
  simpa only [Probe.add,avg_const] using Probe.mono (uniform (Shuffle w)) h

end Deck
namespace Pairing.Fresh

variable {B : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype A] [Fintype B]
    (a : B → A) (e : (S ⊕ B) ≃ Z)
    (hw : ∀ x, v (e x) = Sum.elim w a x)
    (hr : Function.Involutive rev) (j : J → Bool)
    (D : Deck C Z) (hc : D.Compatible rev v) (m : Counts C)
    [Nonempty (Pool rev w (fun s => demand rev a s + (D.deal m hc).stock s))]

def insertion : Probe.Law (Record Z J) :=
  mix (uniform (Pool rev w (fun s => demand rev a s + (D.deal m hc).stock s)))
    (fun P => push (uniform (Attachment P.val a))
      (fun u => (move e hw (P.val.attach u hr)).showBits j))

theorem insertion_cost
    {r c : ℝ} (h₁ : ∀ b, ((D.deal m hc).stock (a b):ℝ) + card B ≤
      Fintype.card {y // Sum.elim w a y = a b} * r) (hn : 0 ≤ c) :
    ShortOrder id c (insertion a e hw hr j D hc m) (D.output hc j m)
      (card B*r*(card B*(8*c))) := by
  let t := movePool (rev:=rev) e hw (D.deal m hc).stock
  let : Nonempty (Pool rev (Sum.elim w a) (D.deal m hc).stock) :=
    ⟨t.symm ⟨D.deal m hc,rfl⟩⟩
  intro F hf
  let f := fun Q : Pairing rev (Sum.elim w a) => F ((move e hw Q).showBits j)
  have hs (P Q : Pairing rev (Sum.elim w a)) :
      f P ≤ f Q + distance id c P.incidence Q.incidence := by
    unfold f
    rw [← move_cost e hw,← bit_cost j]
    exact hf _ _
  have h := add_cost a hr h₁ hn hs
  simp only [insertion,avg_mix,avg_push,Deck.output]
  apply h.trans
  apply le_of_eq
  congr 1
  unfold avg
  refine Fintype.sum_equiv t _ _ (fun P => ?_)
  simp only [uniform,card_congr t]
  rfl

end Pairing.Fresh
end Response.SATGraph
