module

public import SATEnergyFixedWindowRedraw
public import SATEnergyRedrawRead
public import SATEnergyRedrawLaw
@[expose] public section

/-! One common coordinate system for costs and punctured predictions.
Each hidden word sits on a distinct block of the macro-array, including
the degree-zero variable blocks (empty products). -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn
set_option maxHeartbeats 550000

def atSum (b : ℕ) : Fin b ⊕ Fin b ≃ Slate.At b where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun a := if a.2 then .inr a.1 else .inl a.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

variable {Y : Type} [Fintype Y] (s : Frame Y)
abbrev Site := Owners s.u s.V
abbrev Fresh := Seed s.deg s.r s.u
abbrev Tape := RedrawState s.deg s.r s.u
def n : s.Site → ℕ := Sum.elim (fun _ => 3) s.deg
def side : s.Site → Bool := Sum.elim (fun _ => false) (fun _ => true)

def addr : (Σ o : s.Site, Fin (s.n o)) ≃ Slate.At (s.u * 3) :=
  (Equiv.sumSigmaDistrib (fun o : s.Site => Fin (s.n o))).trans
    ((Equiv.sumCongr ((Equiv.sigmaEquivProd (Fin s.u) (Fin 3)).trans finProdFinEquiv)
      (rightIndex s.deg s.l s.r s.matchCount).symm).trans (atSum _))

omit [Fintype Y] in
theorem addr_side (o : s.Site) (k : Fin (s.n o)) : (s.addr ⟨o,k⟩).2 = s.side o := by
  cases o <;> rfl

def observed (z : s.Tape) (i : Slate.At (s.u * 3)) : s.colours :=
  if i.2 then (newSample s).garden.right z i.1 else (newSample s).garden.left z i.1

def letter (o : s.Site) (k : Fin (s.n o)) (u : s.Fresh) : s.colours :=
  s.observed (fun _ => u) (s.addr ⟨o,k⟩)

theorem letter_eq (z : s.Tape) (o : s.Site) (k : Fin (s.n o)) :
    s.observed z (s.addr ⟨o,k⟩) = s.letter o k (z o) := by
  apply Subtype.ext
  cases o with
  | inl i =>
    have h (x : s.Tape) :
        (s.observed x (s.addr ⟨.inl i,k⟩)).val = s.l ((x (.inl i)).1 i,k) :=
      redraw_left s.deg s.l s.r s.matchCount x i k
    exact (h z).trans (h (fun _ => z (.inl i))).symm
  | inr i =>
    have h (x : s.Tape) :
        (s.observed x (s.addr ⟨.inr i,k⟩)).val =
          s.r (variablePerm s.deg s.r (x (.inr i)).2 ⟨i,k⟩) :=
      redraw_right s.deg s.l s.r s.matchCount x i k
    exact (h z).trans (h (fun _ => z (.inr i))).symm

theorem observed_prod (f : Slate.At (s.u * 3) → s.colours → ℝ) :
    avg (newSample s).garden.q (fun z => ∏ i, f i (s.observed z i)) =
      ∏ o : s.Site, avg (Probe.uniform s.Fresh)
        (fun u => ∏ k : Fin (s.n o), f (s.addr ⟨o,k⟩) (s.letter o k u)) := by
  have hx (z : s.Tape) :
      (∏ i, f i (s.observed z i)) =
        ∏ o : s.Site, ∏ k : Fin (s.n o), f (s.addr ⟨o,k⟩) (s.letter o k (z o)) := by
    rw [← Equiv.prod_comp s.addr (fun i => f i (s.observed z i)), Fintype.prod_sigma]
    simp only [letter_eq]
  refine Eq.trans (congrArg (avg (newSample s).garden.q) (funext hx)) ?_
  exact redraw_independent s.deg s.r
    (fun o u => ∏ k : Fin (s.n o), f (s.addr ⟨o,k⟩) (s.letter o k u))

#print axioms addr_side
#print axioms letter_eq
#print axioms observed_prod
end Response.SATModel.EnergyBridge.WindowTrace.Frame
