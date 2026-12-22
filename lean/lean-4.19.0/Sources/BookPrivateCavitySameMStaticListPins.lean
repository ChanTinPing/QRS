module

public import BookPrivateCavitySameMStaticPathPins
public import BookPrivateCavitySameMStaticPathBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem fixedStartHostWalk_length (N : V→Finset V) (k : ℕ) (x : V) {s : List V}
    (h : s∈fixedStartHostWalk N k x) : s.length=k+1 := by
  induction k generalizing x s with
  | zero =>
    simpa [fixedStartHostWalk] using congrArg List.length (Finset.mem_singleton.mp h)
  | succ k ih =>
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    simp only [List.length_cons,ih y hp]

def numberedFromList {k : ℕ} (s : List V) (h : s.length=k+1) (hn : s.Nodup) :
    NumberedTipPath V k :=
  ⟨⟨fun i=>s.get (Fin.cast h.symm i),fun _ _ he=>
     Fin.ext (congrArg (Fin.val : Fin s.length→ℕ) ((List.nodup_iff_injective_get.mp hn) he))⟩⟩

def listAlternatingPins (k : ℕ) (s : List V × Bool) : RowState V :=
  if h : s.1.length=k+1 ∧ s.1.Nodup then
    numberedPathPins (numberedFromList s.1 h.1 h.2)
      (fun i=>if i.val%2=0 then s.2 else !s.2)
  else (∅,∅)

variable [Fintype V]

theorem rootedColoredPath_pins_card (N : V→Finset V) (k : ℕ) (s : List V×Bool)
    (hs : s∈rootedColoredPath N k) :
    (listAlternatingPins k s).1.card+(listAlternatingPins k s).2.card=k+1 := by
  obtain ⟨hw,_⟩ := Finset.mem_product.mp hs
  obtain ⟨hW,hN⟩ := Finset.mem_filter.mp hw
  obtain ⟨x,_,hW⟩ := Finset.mem_biUnion.mp hW
  have hL := fixedStartHostWalk_length N k x hW
  simpa only [listAlternatingPins,dite_eq_left (And.intro hL hN)] using
    numberedPathPins_card (numberedFromList s.1 hL hN) (fun i=>if i.val%2=0 then s.2 else !s.2)

theorem actual_alternating_path_mass_sum (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (k : ℕ) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    (∑ s∈rootedColoredPath (frozenNeighborhood F) k,
      ∑ X∈cappedPinnedRows F uv d parity (listAlternatingPins k s),rowWeight F R p uv M X) ≤
      2*((200*Real.exp 4)*(∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X))*
        (Fintype.card V:ℝ)*z*(117/125:ℝ)^k := by
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let z := pinActivityCap (Fintype.card V)
  let M := exactOutsideFullBudget A sym b Base
  let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
  have hW : 0≤W := Finset.sum_nonneg fun x _=>by unfold rowWeight; positivity
  have hZ' : 0≤z := by unfold z pinActivityCap; positivity
  have hβ : (d:ℝ)*z≤(117/125:ℝ) := (actual_static_positive_pins_final A sym b Base
    (∅,∅) p d parity r uv hData hParity hZ hdLo hdHi hD hRoom hRoom').2
  apply rootedColoredPath_budget (frozenNeighborhood F) d
    (frozenNeighborhood_degree_le A sym b d hD) k _ _ z _ (by positivity) hZ' hβ
  intro s hs
  have hh := (actual_static_positive_pins_final A sym b Base (listAlternatingPins k s) p d parity r uv
    hData hParity hZ hdLo hdHi hD hRoom hRoom').1
  rw [rootedColoredPath_pins_card _ _ _ hs] at hh
  convert hh using 1
  ring

end JSP960.BookPrivateCavity.SameM
