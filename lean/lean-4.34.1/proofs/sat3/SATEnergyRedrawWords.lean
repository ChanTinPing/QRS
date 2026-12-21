module

public import SATEnergyRedrawSites
@[expose] public section

/-! A word is drawn uniformly among records of the requisite type,
not uniformly among distinct words: repeated records count repeatedly. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
variable {Y : Type} [Fintype Y] (s : Frame Y)

def clauseWord (i : Fin s.u) (k : Fin 3) : s.colours :=
  live s.l (finProdFinEquiv (i,k))

def variableWord (v : s.V) (k : Fin (s.deg v)) : s.colours :=
  live s.l ((rightIndex s.deg s.l s.r s.matchCount).symm ⟨v,k⟩)

def typedWord (v : s.V) (y : RowOf s.deg s.r v) (k : Fin (s.deg v)) : s.colours :=
  s.variableWord y.val (finCongr (congrArg Sigma.fst y.property).symm k)

omit [Fintype Y] in
theorem clauseWord_val (i : Fin s.u) (k : Fin 3) :
    (s.clauseWord i k).val = s.l (i,k) := by
  change s.l (finProdFinEquiv.symm (finProdFinEquiv (i,k))) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype Y] in
theorem variableWord_val (v : s.V) (k : Fin (s.deg v)) :
    (s.variableWord v k).val = s.r ⟨v,k⟩ :=
  redraw_match s.deg s.l s.r s.matchCount ⟨v,k⟩

theorem letter_left_eq (i : Fin s.u) (k : Fin 3) (z : s.Fresh) :
    s.letter (.inl i) k z = s.clauseWord (z.1 i) k := by
  apply Subtype.ext
  rw [clauseWord_val]
  exact redraw_left s.deg s.l s.r s.matchCount (fun _ => z) i k

theorem letter_right_eq (v : s.V) (k : Fin (s.deg v)) (z : s.Fresh) :
    s.letter (.inr v) k z = s.typedWord v (rowPermAt s.deg s.r v z ⟨v,rfl⟩) k := by
  apply Subtype.ext
  let y := rowPermAt s.deg s.r v z ⟨v,rfl⟩
  exact (redraw_right s.deg s.l s.r s.matchCount (fun _ => z) v k).trans
    (s.variableWord_val y.val (finCongr (congrArg Sigma.fst y.property).symm k)).symm

theorem letter_left_avg (i : Fin s.u) (g : (Fin 3 → s.colours) → ℝ) :
    avg (Probe.uniform s.Fresh) (fun z => g (fun k => s.letter (.inl i) k z)) =
      avg (Probe.uniform (Fin s.u)) (fun j => g (s.clauseWord j)) := by
  simp_rw [s.letter_left_eq]
  exact left_uniform s.deg s.r i (fun j => g (s.clauseWord j))

theorem letter_right_avg (v : s.V) (g : (Fin (s.deg v) → s.colours) → ℝ) :
    avg (Probe.uniform s.Fresh) (fun z => g (fun k => s.letter (.inr v) k z)) =
      avg (Probe.uniform (RowOf s.deg s.r v)) (fun y => g (s.typedWord v y)) := by
  simp_rw [s.letter_right_eq]
  exact right_uniform s.deg s.r v (u:=s.u) (fun y => g (s.typedWord v y))

#print axioms letter_left_avg
#print axioms letter_right_avg
end Response.SATModel.EnergyBridge.WindowTrace.Frame
