module

public import Response.ERLower.BlankSew
public import Response.ERLower.SingleWindow
public import Response.SATGraph.Cells
@[expose] public section

/-! A real old single-pool trial: independent public/word data and iid
requests, then compatible ordered injection. The posterior records
precisely the public tag and visible pair graph. -/
open Fintype Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Pins
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S] {rev : A → A} {m h H : ℕ}

def prefixLaw (q : Probe.Law Z) (s : Probe.Law A) (m : ℕ) :
    Probe.Law (Z × (Fin m → A)) :=
  mix q (fun z => push (iid s (Fin m)) (fun r => (z,r)))

structure SingleStage (rev : A → A) (Z Y S : Type) [Fintype Z] [Fintype S]
    (m h H : ℕ) where
  hr : Function.Involutive rev
  q : Probe.Law Z
  requests : Probe.Law A
  words : Z → S → A
  label : Z → Y
  event : Z × (Fin m → A) → Prop
  positive : bad (prefixLaw q requests m) event<1
  size : card S=2*m+H
  buffer : ∀ z, event z → ∀ a,
    demand rev (asks rev z.2) a+h≤(Pairing.blank rev (words z.1)).stock a

namespace SingleStage

variable (B : SingleStage rev Z Y S m h H)

abbrev Prefix := {z // B.event z}
abbrev Injection (z : B.Prefix) := BlankOrder rev (B.words z.val.1) z.val.2
abbrev Hidden := Σ z,B.Injection z

instance matched_prefix (z : B.Prefix) : Nonempty (B.Injection z) := by
  apply (has_attachment _ _).mpr
  intro a
  exact (Nat.le_add_right _ _).trans (B.buffer z.val z.property a)

def original : Probe.Law B.Hidden :=
  stacked (select _ _ B.positive) (fun z => uniform (B.Injection z))

def raw (w : B.Hidden) : Z := w.1.val.1
def tags (w : B.Hidden) : S → A := B.words (B.raw w)

def state (w : B.Hidden) : Pairing rev (B.tags w) := sewBlank B.hr w.2

def seen (w : B.Hidden) : Y × Graph S := (B.label (B.raw w),(B.state w).adj)

def canonicalPrefix (z : B.Prefix) : B.Injection z :=
  Classical.choice inferInstance

/-- The independent, buffered prefix really has the uniform compatible
graph law after the hidden request order is forgotten. -/
theorem original_write (f : (z : B.Prefix) → Pairing rev (B.words z.val.1) → ℝ) :
    avg B.original (fun w => f w.1 (B.state w)) =
      avg (select _ _ B.positive) (fun z =>
        avg (uniform (Pairing.Pool rev (B.words z.val.1)
          (sewBlank B.hr (B.canonicalPrefix z)).stock)) (fun P => f z P.val)) := by
  rw [original,avg_stacked]
  apply congrArg (avg _)
  funext z
  exact uniform_sewBlank B.hr (B.canonicalPrefix z) (fun P => f z P.val)


theorem stock_buffer (w : B.Hidden) (a : A) : h≤(B.state w).stock a := by
  have he := (Pairing.blank rev (B.tags w)).sew_stock w.2 B.hr a
  change demand rev (asks rev w.1.val.2) a + (B.state w).stock a =
    (Pairing.blank rev (B.words w.1.val.1)).stock a at he
  have hb := B.buffer w.1.val w.1.property a
  omega

theorem holes_correct (w : B.Hidden) : card {x : S // (B.state w).Hole x}=H := by
  have hh := blank_hole_count B.hr w.2
  change card {x : S // (sewBlank B.hr w.2).Hole x}+card (Fin m × Bool)=card S at hh
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,B.size] at hh
  change card {x : S // (sewBlank B.hr w.2).Hole x}=H
  omega

variable [Fintype Y]

abbrev Row := Seen B.original B.seen
abbrev Inside (y : B.Row) := Cell B.original B.seen y

def rowLaw : Probe.Law B.Row := active (push B.original B.seen)
def posterior (y : B.Row) : Probe.Law (B.Inside y) := inCell B.original B.seen y

def holeNumbering (y : B.Row) : Fin H ≃ {x : S // ∀ z,¬y.val.2 x z} :=
  Fintype.equivOfCardEq (by
    obtain ⟨w⟩ := witness B.original B.seen y
    have e : (B.state w.val).adj=y.val.2 := congrArg Prod.snd w.property
    rw [Fintype.card_fin,← e]
    convert (B.holes_correct w.val).symm using 1
    exact congrArg (@Fintype.card {x : S // (B.state w.val).Hole x}) (Subsingleton.elim _ _))

theorem actual_row_average (f : Y × Graph S → B.Hidden → ℝ) :
    avg B.rowLaw (fun y => avg (B.posterior y) (fun w => f y.val w.val)) =
      avg B.original (fun w => f (B.seen w) w) :=
  label_avg B.original B.seen f

variable {U L : Type} [Fintype U] [Fintype L]

def physical_window (y : B.Row)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h) :
    SingleWindowData rev (Fin H) S L (B.Inside y) U (L → A) h :=
  bufferedWindow (B.posterior y) (fun w => B.tags w.val) (fun w => B.state w.val) y.val.2
    (fun w => congrArg Prod.snd w.property) (B.holeNumbering y) u star (iid B.requests L)
      (fun w => w) layout (fun w a => B.stock_buffer w.val a)

variable [Nonempty S] [Nonempty A] [NeZero H]

theorem real_row_price (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
    (p : A → ℝ) (hp : ∀ a,p a∈Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0≤ε)
    (hc : (H:ℝ)^h≤C)
    (hb : ∀ u,normalizer p (rev ∘ star u)≤C)
    (hq : ∀ v,normalizer p (rev ∘ asks rev v ∘ layout.symm)≤C) (hr : 0<r) :
    let M := fun y => B.physical_window y u star layout
    4*ε^3 * (∑ t ∈ range N,
      (Response.ER.Profile.entropy (announce B.rowLaw (fun y => y.val.1)
        (fun y => (M y).window.repaired (uniform (S × A)) t)) -
       Response.ER.Profile.entropy (announce B.rowLaw (fun y => y.val.1)
        (fun y => (M y).window.bigger (uniform (S × A)) t)))) ≤
          avg B.rowLaw (fun y => (M y).window.bill (uniform (S × A)) p N ε
            ((card (S × A):ℝ)/card (Fin H)) C r) := by
  intro M
  apply one_pool_mixture M B.rowLaw (fun y => y.val.1) ?_ p hp N hε ?_ (fun _ => hb) (fun _ => hq) hr
  · intro x y hxy hg
    apply Subtype.ext
    exact Prod.ext hxy hg
  · simpa only [Fintype.card_fin] using hc

end SingleStage
end Response.ERLower

#print axioms Response.ERLower.SingleStage.original_write
#print axioms Response.ERLower.SingleStage.actual_row_average
#print axioms Response.ERLower.SingleStage.real_row_price
