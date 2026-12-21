module

public import Response.SATGraph.PublicFibre
@[expose] public section

/-!
# Fixed block on a random old graph

A row of the mixture is a public old graph and the visible type data.
Its hidden alphabet and the two packet alphabets may vary from row to
row. We need neither frequencies exactly rational nor a restriction to
one posterior atom. All pins in this comparison concern the old state.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I S L W U V J : Type} {rev : A → A} {k : ℕ}

structure Window (rev : A → A) (I S L W U V J : Type) [Fintype W] [Fintype U] [Fintype V]
    (k : ℕ) where
  base : Probe.Law W
  word : W → S → A
  pool : ∀ z, Pairing rev (word z)
  graph : Graph S
  common : ∀ z, (pool z).adj = graph
  table : Tables A I S
  shared : ∀ z, table.Exact (pool z)
  query : J → Query W
  add : Printing table rev U (Graph (S ⊕ Fin k)) k
  repair : Printing table rev V (Graph S × (L → S × S)) k
  layout : (L × Bool) ≃ Fin k
  grows : add.emit = Graph.grow graph
  patches : repair.emit = Graph.stitch layout graph
  add_ok : ∀ z u, Nonempty (Pairing.Attachment (pool z) (add.word u))
  repair_ok : ∀ z v, Nonempty (Pairing.Attachment (pool z) (repair.word v))

namespace Window

abbrev Transcript (J : Type) (t : ℕ) := Fin t → J × Bool

section Row

variable [Fintype W] [Fintype U] [Fintype V] [Fintype J]
    [Fintype S] [Fintype L] [Fintype I] [Nonempty I]
    (M : Window rev I S L W U V J k) (μ : Probe.Law J)

def bigger (t : ℕ) : Probe.Law (Transcript J t × Graph (S ⊕ Fin k)) := by
  letI := M.add_ok
  exact mix M.base (wire (pins μ M.query t) (fun z _ => M.add.printLaw M.word M.pool z))

def repaired (t : ℕ) : Probe.Law (Transcript J t × Graph S × (L → S × S)) := by
  letI := M.repair_ok
  exact mix M.base (wire (pins μ M.query t) (fun z _ => M.repair.printLaw M.word M.pool z))

omit [Fintype L] [Fintype I] [Nonempty I] in
theorem bigger_read (t : ℕ) (x : Transcript J t × Graph (S ⊕ Fin k))
    (h : 0 < (M.bigger μ t).w x) : Graph.old x.2 = M.graph := by
  let := M.add_ok
  apply M.add.recover M.word M.pool M.base (pins μ M.query t) M.graph Graph.old _ x h
  intro z u d
  rw [M.grows,Graph.old_grow]

omit [Fintype I] [Nonempty I] in
theorem repair_read (t : ℕ) (x : Transcript J t × Graph S × (L → S × S))
    (h : 0 < (M.repaired μ t).w x) : Graph.remove x.2 = M.graph := by
  let := M.repair_ok
  apply M.repair.recover M.word M.pool M.base (pins μ M.query t) M.graph Graph.remove _ x h
  intro z v d
  rw [M.patches,Graph.remove_stitch]
  rw [← M.common z]
  exact d.unused

def bill (p : A → ℝ) (N : ℕ) (ε D C r : ℝ) :=
  4*ε^3 * (scan μ M.query (M.table.score M.word M.add.packet p) N M.base -
    scan μ M.query (M.table.score M.word M.repair.packet p) N M.base) +
  M.table.charge M.word M.add.packet M.base p N ε D C r +
  M.table.charge M.word M.repair.packet M.base p N ε D C r

theorem row_bound {D : ℝ}
    (cover : ∀ b, Covers μ M.query (uniform I) (fun i => M.table.tests M.word (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C)
    (hb : ∀ u, normalizer p (M.add.packet.request u) ≤ C)
    (hr' : ∀ u, normalizer p (M.repair.packet.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ t ∈ range N,
      (Profile.entropy (M.repaired μ t) - Profile.entropy (M.bigger μ t))) ≤
        M.bill μ p N ε D C r := by
  let := M.add_ok
  let := M.repair_ok
  exact M.add.physical_difference M.word M.pool M.base M.repair M.shared cover p hp N
    hε hc hb hr' hr

end Row

variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype S] [Fintype L]
    [Fintype I] [Nonempty I]
    {W' U' V' : X → Type} [∀ x, Fintype (W' x)] [∀ x, Fintype (U' x)] [∀ x, Fintype (V' x)]

theorem observed_step (M : ∀ x : X, Window rev I S L (W' x) (U' x) (V' x) J k)
    (q : Probe.Law X) (lab : X → Y)
    (hid : ∀ x x', lab x = lab x' → (M x).graph = (M x').graph → x = x')
    (μ : Probe.Law J) {D : ℝ}
    (cover : ∀ x b, Covers μ (M x).query (uniform I)
      (fun i => (M x).table.tests (M x).word (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C)
    (hb : ∀ x u, normalizer p ((M x).add.packet.request u) ≤ C)
    (hr' : ∀ x u, normalizer p ((M x).repair.packet.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ t ∈ range N,
      (Profile.entropy (announce q lab (fun x => (M x).repaired μ t)) -
       Profile.entropy (announce q lab (fun x => (M x).bigger μ t)))) ≤
    avg q (fun x => (M x).bill μ p N ε D C r) := by
  refine public_fibre_bound q lab (fun t x => (M x).bigger μ t)
    (fun t x => (M x).repaired μ t) ?_ ?_ _ ?_
  · intro t
    exact visible_of_readout _ (fun y => Graph.old y.2) hid (fun x => (M x).bigger_read μ t)
  · intro t
    exact visible_of_readout _ (fun y => Graph.remove y.2) hid (fun x => (M x).repair_read μ t)
  · intro x
    exact (M x).row_bound μ (cover x) p hp N hε hc (hb x) (hr' x) hr

end Window
end Response.SATGraph
