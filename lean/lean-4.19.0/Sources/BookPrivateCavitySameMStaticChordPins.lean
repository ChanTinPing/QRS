module

public import BookPrivateCavitySameMStaticListPins
public import BookPrivateCavitySameMStaticChordBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem actual_alternating_chord_mass_sum (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (k : ℕ) (c : Bool) (T : ℝ) (hT : 0≤T)
    (hTrace : ((Matrix.trace (frozenAdjMatrix
        (frozenNeighborhood (fullExposedEdges A sym b)) ^ (k+2)) : ℕ) : ℝ)≤T*(d:ℝ)^(k+2)) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ x,∑ q∈closedChordWitness (frozenNeighborhood F) k x,
      if q.1.Nodup then
        ∑ X∈cappedPinnedRows F uv d parity (listAlternatingPins k (q.1,c)),rowWeight F R p uv M X
      else 0) ≤ ((200*Real.exp 4)*W)*T*(d:ℝ)^2*z*(117/125:ℝ)^k := by
  dsimp only
  let F := fullExposedEdges A sym b
  let z := pinActivityCap (Fintype.card V)
  let W := ∑ X∈cappedRowStates F uv d parity,
    rowWeight F (fullMaskedEdges b) p uv (exactOutsideFullBudget A sym b Base) X
  have hW : 0≤W := Finset.sum_nonneg fun x _=>by unfold rowWeight; positivity
  have hZ' : 0≤z := by unfold z pinActivityCap; positivity
  have hβ : (d:ℝ)*z≤(117/125:ℝ) := (actual_static_positive_pins_final A sym b Base
    (∅,∅) p d parity r uv hData hParity hZ hdLo hdHi hD hRoom hRoom').2
  apply frozenChord_weight_budget (frozenNeighborhood F) k (d:ℝ) z (117/125) ((200*Real.exp 4)*W) T
    (by positivity) hZ' (by positivity) hT hβ hTrace
  intro x q hq
  split
  next hn =>
    have hmem : (q.1,c)∈rootedColoredPath (frozenNeighborhood F) k := by
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_,hn⟩,Finset.mem_univ _⟩
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1⟩
    have hh := (actual_static_positive_pins_final A sym b Base (listAlternatingPins k (q.1,c)) p d parity r uv
      hData hParity hZ hdLo hdHi hD hRoom hRoom').1
    rw [rootedColoredPath_pins_card _ _ _ hmem] at hh
    convert hh using 1
    ring
  next _ => positivity

end JSP960.BookPrivateCavity.SameM
