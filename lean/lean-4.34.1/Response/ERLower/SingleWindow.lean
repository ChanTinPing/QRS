module

public import Response.SATGraph.ActualStep
@[expose] public section

/-! The common-base entropy comparison for a pool with no public sides.
Every hidden letter uses the same physical numbering of the holes;
the alphabet may contain self-reversing symbols. -/
open Real Finset Equiv Fintype Response.ER Response.ER.Probe Response.ER.Pins
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph

variable {A I S L W U V : Type} {rev : A → A} {k : ℕ}

def onePoolTable (e : I ↪ S) : Tables A I S where
  pick _ := e
  separate := fun h => e.injective h

theorem onePoolTable_exact {G : Graph S} (e : I ≃ {x : S // ∀ y,¬G x y})
    {w : S → A} (P : Pairing rev w) (h : P.adj=G) :
    (onePoolTable (A:=A) (e.toEmbedding.trans (Function.Embedding.subtype _))).Exact P := by
  constructor
  · intro a i y
    rw [h]
    exact (e i).property y
  · intro x hx
    have hh : ∀ y,¬G x y := by rw [← h]; exact hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hh⟩
    exact ⟨i,congrArg Subtype.val hi⟩

structure SingleWindowData (rev : A → A) (I S L W U V : Type)
    [Fintype W] [Fintype U] [Fintype V] (k : ℕ) where
  base : Probe.Law W
  words : W → S → A
  pool : ∀ z, Pairing rev (words z)
  graph : Graph S
  common : ∀ z,(pool z).adj=graph
  holes : I ≃ {x : S // ∀ y,¬graph x y}
  star : Probe.Law U
  starWord : U → Fin k → A
  pairs : Probe.Law V
  pairWord : V → L → A
  layout : (L × Bool) ≃ Fin k
  star_ok : ∀ z u,Nonempty (Pairing.Attachment (pool z) (starWord u))
  pair_ok : ∀ z v,Nonempty ((pool z).Order (pairWord v))

theorem buffer_attachment {J : Type} [Fintype J] [Fintype S] {w : S → A}
    (P : Pairing rev w) (u : J → A) (h : ∀ a,card J≤P.stock a) :
    Nonempty (Pairing.Attachment P u) := by
  apply (P.has_attachment u).mpr
  intro a
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (h a)

/-- At most k old sockets are needed anywhere in the block; the test
is on the original hidden pool, not on an already selected outcome. -/
def bufferedWindow [Fintype W] [Fintype U] [Fintype V] [Fintype S] [Fintype L]
    (base : Probe.Law W) (words : W → S → A) (pool : ∀ z,Pairing rev (words z))
    (g : Graph S) (hgraph : ∀ z,(pool z).adj=g)
    (holes : I ≃ {x : S // ∀ y,¬g x y})
    (star : Probe.Law U) (starWord : U → Fin k → A)
    (pairs : Probe.Law V) (pairWord : V → L → A) (layout : (L × Bool) ≃ Fin k)
    (hbuf : ∀ z a,k≤(pool z).stock a) :
    SingleWindowData rev I S L W U V k where
  base := base
  words := words
  pool := pool
  graph := g
  common := hgraph
  holes := holes
  star := star
  starWord := starWord
  pairs := pairs
  pairWord := pairWord
  layout := layout
  star_ok z u := buffer_attachment (pool z) (starWord u) (fun a => by simpa using hbuf z a)
  pair_ok z v := buffer_attachment (pool z) (Pairing.asks rev (pairWord v)) (fun a => by
    rw [Fintype.card_congr layout,Fintype.card_fin]
    exact hbuf z a)

namespace SingleWindowData
variable [Fintype W] [Fintype U] [Fintype V] (M : SingleWindowData rev I S L W U V k)

def numbering : I ↪ S := M.holes.toEmbedding.trans (Function.Embedding.subtype _)

def window : Window rev I S L W U V (S × A) k where
  base := M.base
  word := M.words
  pool := M.pool
  graph := M.graph
  common := M.common
  table := onePoolTable M.numbering
  shared z := onePoolTable_exact M.holes (M.pool z) (M.common z)
  query := Tables.colour M.words
  add := {
    law := M.star
    word := M.starWord
    row := fun _ => M.numbering
    visible := fun _ _ => rfl
    emit := Graph.grow M.graph
    unique := Graph.grow_injective M.graph }
  repair := {
    law := M.pairs
    word := fun v => Pairing.asks rev (M.pairWord v) ∘ M.layout.symm
    row := fun _ => M.numbering
    visible := fun _ _ => rfl
    emit := Graph.stitch M.layout M.graph
    unique := Graph.stitch_injective M.layout M.graph }
  layout := M.layout
  grows := rfl
  patches := rfl
  add_ok := M.star_ok
  repair_ok z v :=
    ⟨((M.pool z).recode M.layout (M.pairWord v)) ((M.pair_ok z v).some)⟩

variable [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype L]

omit [Fintype L] in
theorem covered_pins (a : A) :
    Covers (uniform (S × A)) M.window.query (uniform I)
      (fun i => M.window.table.tests M.words (i,a)) ((card (S × A):ℝ)/card I) :=
  M.window.table.covered M.words a

theorem one_pool_row
    (p : A → ℝ) (hp : ∀ a,p a ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0≤ε)
    (hc : (card I:ℝ)^k≤C)
    (hb : ∀ u,normalizer p (rev ∘ M.starWord u)≤C)
    (hr' : ∀ v,normalizer p (rev ∘ Pairing.asks rev (M.pairWord v) ∘ M.layout.symm)≤C) (hr : 0<r) :
    4*ε^3 * (∑ t ∈ range N,
      (Response.ER.Profile.entropy (M.window.repaired (uniform (S × A)) t) -
       Response.ER.Profile.entropy (M.window.bigger (uniform (S × A)) t))) ≤
        M.window.bill (uniform (S × A)) p N ε ((card (S × A):ℝ)/card I) C r := by
  apply M.window.row_bound (uniform (S × A)) (M.covered_pins) p hp N hε hc hb ?_ hr
  exact hr'

end SingleWindowData

variable {X Y : Type} [Fintype X] [Fintype Y]
    {W' U' V' : X → Type} [∀ x,Fintype (W' x)] [∀ x,Fintype (U' x)] [∀ x,Fintype (V' x)]
    [Fintype I] [Nonempty I] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [Fintype L]

/-- The added/repair observations both recover the same public base and
type data. It is not necessary to condition on one favourable base. -/
theorem one_pool_mixture
    (M : ∀ x : X, SingleWindowData rev I S L (W' x) (U' x) (V' x) k)
    (q : Probe.Law X) (lab : X → Y)
    (hid : ∀ x x',lab x=lab x' → (M x).graph=(M x').graph → x=x')
    (p : A → ℝ) (hp : ∀ a,p a∈Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0≤ε)
    (hc : (card I:ℝ)^k≤C)
    (hb : ∀ x u,normalizer p (rev ∘ (M x).starWord u)≤C)
    (hr' : ∀ x v,normalizer p (rev ∘ Pairing.asks rev ((M x).pairWord v) ∘ (M x).layout.symm)≤C) (hr : 0<r) :
    4*ε^3 * (∑ t ∈ range N,
      (Response.ER.Profile.entropy (announce q lab (fun x => (M x).window.repaired (uniform (S × A)) t)) -
       Response.ER.Profile.entropy (announce q lab (fun x => (M x).window.bigger (uniform (S × A)) t)))) ≤
         avg q (fun x => (M x).window.bill (uniform (S × A)) p N ε ((card (S × A):ℝ)/card I) C r) :=
  Window.observed_step (fun x => (M x).window) q lab hid (uniform (S × A))
    (fun x a => (M x).covered_pins a) p hp N hε hc hb hr' hr

end Response.ERLower

#print axioms Response.ERLower.onePoolTable_exact
#print axioms Response.ERLower.SingleWindowData.one_pool_row
#print axioms Response.ERLower.one_pool_mixture
