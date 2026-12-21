module

public import BookPrivateCavitySameMStaticPathGaps
public import BookPrivateCavitySameMReservoirActualPins
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [DecidableEq V]

/-- The two pin rows assigned to the slots of a simple coloured path. -/
def numberedPathPins {k : ℕ} (P : NumberedTipPath V k) (c : Fin (k+1) → Bool) :
    RowState V :=
  (((Finset.univ.filter fun i => c i=true).image P.tip),
   ((Finset.univ.filter fun i => c i=false).image P.tip))

theorem numberedPathPins_card {k : ℕ} (P : NumberedTipPath V k) (c : Fin (k+1) → Bool) :
    (numberedPathPins P c).1.card+(numberedPathPins P c).2.card=k+1 := by
  classical
  unfold numberedPathPins
  simp only [Finset.card_image_of_injective _ P.tip.injective]
  let T := (Finset.univ : Finset (Fin (k+1))).filter fun i=>c i=true
  let F := (Finset.univ : Finset (Fin (k+1))).filter fun i=>c i=false
  change T.card+F.card=k+1
  have hd : Disjoint T F := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    rw [h₁] at h₂
    contradiction
  have hU : T∪F=Finset.univ := by
    ext i
    cases hi : c i <;> simp [T,F,hi]
  rw [←Finset.card_union_of_disjoint hd,hU,Finset.card_univ,Fintype.card_fin]

variable [Fintype V]

/-- Unnormalised mass for a prescribed proper colouring of a simple frozen path, over
the actual finite fixed-M two-row completion kernel. -/
theorem actual_numbered_path_pin_weight (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    {k : ℕ} (P : NumberedTipPath V k) (c : Fin (k+1) → Bool) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    (∑ X∈cappedPinnedRows F uv d parity (numberedPathPins P c),rowWeight F R p uv M X) ≤
      (200*Real.exp 4)*z^(k+1)*(∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X) := by
  have h := (actual_static_positive_pins_final A sym b Base (numberedPathPins P c) p d parity r uv
    hData hParity hZ hdLo hdHi hD hRoom hRoom').1
  rw [numberedPathPins_card] at h
  exact h

end JSP960.BookPrivateCavity.SameM
