module

public import Response.SATGraph.Cells
public import Response.SATGraph.SideHoles
@[expose] public section

/-!
# The actual old-graph posterior

The state stored here excludes the fresh block, the trial location and
all pins. It includes the original hidden word, accepted prefix, and
uniform old matching. Its observable partition retains precisely the
declared public label and untyped physical graph.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite
open Pairing

theorem demand_bound {A I : Type} [Fintype I] (rev : A → A) (v : I → A) (s : A) :
    demand rev v s ≤ Fintype.card I := Fintype.card_subtype_le _

structure Stage (A Z Y L R : Type) [Fintype A] [Fintype Z] [Fintype L] [Fintype R]
    (m h H : ℕ) where
  q : Probe.Law Z
  p : Probe.Law A
  left : Z → L → A
  right : Z → R → A
  showLabel : Z → Y
  event : Z × (Fin m → A) → Prop
  positive : bad (sample q p (Fin m)) event < 1
  room : ∀ z, event z → usable (left z.1) (right z.1) z.2 h
  sizeLeft : Fintype.card L = m+H
  sizeRight : Fintype.card R = m+H

namespace Stage
variable {A Z Y L R : Type} [Fintype A] [Fintype Z] [Fintype L] [Fintype R]
    {m h H : ℕ} (B : Stage A Z Y L R m h H)

abbrev Prefix := {z // B.event z}

abbrev Match (z : B.Prefix) := Pool flip (col (B.left z.val.1) (B.right z.val.1))
  ((deck (B.left z.val.1) (B.right z.val.1)).deal (pile z.val.2) (compatible _ _)).stock

abbrev Hidden := Σ z, B.Match z

def prior : Probe.Law B.Hidden :=
  stacked (select _ _ B.positive) (fun z => uniform (B.Match z))

def raw (w : B.Hidden) := w.1.val.1

def tags (w : B.Hidden) := col (B.left (B.raw w)) (B.right (B.raw w))

def state (w : B.Hidden) : Pairing flip (B.tags w) := w.2.val

def publicRow (w : B.Hidden) : Y × Graph (L ⊕ R) := (B.showLabel (B.raw w),(B.state w).adj)

theorem qty (w : B.Hidden) (s : Bool × A) : h ≤ (B.state w).stock s := by
  obtain ⟨⟨⟨z,u⟩,hu⟩,P,hP⟩ := w
  change h ≤ P.stock s
  rcases s with ⟨b,a⟩
  rw [hP]
  change h ≤ tally (B.left z) (B.right z) (pile u) (b,a)
  have hl : pile u a + h ≤ cap (B.left z) (B.right z) a := B.room (z,u) hu a
  have he := paired_count (B.left z) (B.right z) a (pile u)
    ((Nat.le_add_right _ _).trans hl) b
  have hr : pile u a + h ≤ pile (col (B.left z) (B.right z)) (b,a) := by
    cases b
    · rw [pile_false]; exact hl.trans (min_le_left _ _)
    · rw [pile_true]; exact hl.trans (min_le_right _ _)
  omega

theorem accepts (w : B.Hidden) (v : Fin h → Bool × A) :
    Nonempty ((B.state w).Attachment v) := by
  apply (has_attachment _ _).mpr
  intro s
  have hc : demand flip v s ≤ Fintype.card (Fin h) := demand_bound _ _ _
  rw [Fintype.card_fin] at hc
  exact hc.trans (B.qty w s)

theorem open_count (w : B.Hidden) (b : Bool) :
    Fintype.card (Open (B.state w).adj b) = H := by
  obtain ⟨⟨⟨z,u⟩,hu⟩,P,hP⟩ := w
  exact open_size (B.left z) (B.right z) u P hP
    (fun a => (Nat.le_add_right _ _).trans (B.room (z,u) hu a))
    (by rw [Fintype.card_fin]; exact B.sizeLeft)
    (by rw [Fintype.card_fin]; exact B.sizeRight) b

variable [Fintype Y]

abbrev Row := Seen B.prior B.publicRow

abbrev Inside (y : B.Row) := Cell B.prior B.publicRow y

def numbering (y : B.Row) (b : Bool) : Fin H ≃ Open y.val.2 b :=
  Fintype.equivOfCardEq (by
    obtain ⟨w⟩ := witness B.prior B.publicRow y
    have he : (B.state w.val).adj = y.val.2 := congrArg Prod.snd w.property
    rw [Fintype.card_fin,← he,open_count])

def table (y : B.Row) : Tables (Bool × A) (Fin H) (L ⊕ R) :=
  board y.val.2 (B.numbering y)

theorem shared (y : B.Row) (w : B.Inside y) :
    (B.table y).Exact (B.state w.val) :=
  board_exact _ _ _ _ _ (congrArg Prod.snd w.property)

end Stage

end Response.SATGraph.Bipartite
