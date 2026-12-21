module

public import Response.SATGraph.Readout
@[expose] public section

/-!
# A public old graph and an independent new public mark

The only extra observation on the repair side is the ordered list of
repaired pairs. On the addition side the fresh mark belongs together
with the other public information. On both sides different full words
with the same public mark are mixed *before* entropy is taken.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Bipartite.Stage
open Pairing

variable {A Z X D Y L R J : Type} [Fintype A] [Fintype Z] [Fintype X] [Fintype D]
    [Fintype Y] [Fintype L] [Fintype R] {m h H b : ℕ}
    (B : Stage A Z Y L R m h H) (C : Batch A X D h)
    (layout : Fin b × Bool ≃ Fin h) (test : J → Z → Bool)
    [Fintype J] (μ : Probe.Law J) (t : ℕ)


abbrev TicketRow := C.Part × B.Row

def indices : Probe.Law (B.TicketRow C) :=
  cross (active (push C.μ C.tag)) (active (push B.prior B.publicRow))

def visibleMark (z : B.TicketRow C) : D × Y := (z.1.val,z.2.val.1)

def rooms (z : B.TicketRow C) := B.frame C layout test z.2 z.1

omit [Fintype J] in
theorem distinguish (z z' : B.TicketRow C) (h₁ : B.visibleMark C z = B.visibleMark C z')
    (h₂ : (B.rooms C layout test z).graph = (B.rooms C layout test z').graph) :
    z = z' := by
  have h₃ := congrArg Prod.fst h₁
  have h₄ := congrArg Prod.snd h₁
  exact Prod.ext (Subtype.ext h₃) (Subtype.ext (Prod.ext h₄ h₂))

def plusCoord (D Y J S : Type) (t : ℕ) :
    ((D × Y) × Window.Transcript J t × S) ≃ ((D × Y × Window.Transcript J t) × S) where
  toFun z := ((z.1.1,z.1.2,z.2.1),z.2.2)
  invFun z := ((z.1.1,z.1.2.1),z.1.2.2,z.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def pairCoord (D Y J S : Type) (t : ℕ) :
    ((D × Y) × Window.Transcript J t × S) ≃ (D × (Y × Window.Transcript J t) × S) where
  toFun z := (z.1.1,(z.1.2,z.2.1),z.2.2)
  invFun z := ((z.1,z.2.1.1),z.2.1.2,z.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def plusLaw := Window.showBig μ t (B.rooms C layout test) (B.indices C) (B.visibleMark C)
  (plusCoord D Y J (Graph ((L ⊕ R) ⊕ Fin h)) t)

def pairLaw := Window.showSmall μ t (B.rooms C layout test) (B.indices C) (B.visibleMark C)
  (pairCoord D Y J (Graph (L ⊕ R) × (Fin b → pairSpace L R)) t)

def power (a : Bool × A) := B.p.w a.2

variable [NeZero H]

def charges (N : ℕ) (ε K r : ℝ) :=
  avg (B.indices C) fun z => (B.rooms C layout test z).bill μ B.power N ε
    ((Fintype.card J:ℝ) / Fintype.card (Fin H)) K r

theorem compare [Nonempty J]
    (u : (L ⊕ R) × (Bool × A) ↪ J)
    (hcheck : ∀ z s c, test (u (s,c)) z = decide (col (B.left z) (B.right z) s = c))
    (hp : ∀ a, 0 < B.p.w a)
    (N : ℕ) {ε K r : ℝ} (hε : 0 ≤ ε)
    (hc : (H:ℝ)^h ≤ K)
    (hb : ∀ z : Fin h → Bool × A, normalizer B.power z ≤ K) (hr : 0 < r) :
    4*ε^3 * (∑ i ∈ range N,
      (Profile.entropy (B.pairLaw C layout test (uniform J) i) -
       Profile.entropy (B.plusLaw C layout test (uniform J) i))) ≤
      B.charges C layout test (uniform J) N ε K r := by
  refine Window.readout_step (uniform J) (B.rooms C layout test) (B.indices C)
    (B.visibleMark C)
    (B:=fun i => (D × Y × Window.Transcript J i) × Graph ((L ⊕ R) ⊕ Fin h))
    (R:=fun i => D × (Y × Window.Transcript J i) × Graph (L ⊕ R) × (Fin b → pairSpace L R))
    (bigInst:=fun _ => inferInstance) (smInst:=fun _ => inferInstance)
    (plusCoord D Y J (Graph ((L ⊕ R) ⊕ Fin h)))
    (pairCoord D Y J (Graph (L ⊕ R) × (Fin b → pairSpace L R)))
    (B.distinguish C layout test)
    (fun z => B.frame_cover C layout test u hcheck z.2 z.1)
    B.power (fun a => ⟨hp a.2,max_one B.p a.2⟩) N hε ?_ (fun _ _ => hb _) (fun _ _ => hb _) hr
  simpa only [Fintype.card_fin] using hc

end Response.SATGraph.Bipartite.Stage
