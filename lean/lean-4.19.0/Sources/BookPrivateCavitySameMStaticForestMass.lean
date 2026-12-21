module

public import BookPrivateCavitySameMStaticForestColorCounts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- True probability mass for a bounded number of attached paths with fixed lengths
and seeds in the exact exterior kernel. Number of pins is vertices, not incidences. -/
theorem actual_conditional_forest_mass (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (S : Finset V) (ks : List ℕ) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let N := frozenNeighborhood F
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ ps∈forestAttachmentRoster N ks S,∑ c∈forestColourRoster N S ps,
      ∑ X∈cappedPinnedRows F uv d parity (forestPins S ps c),rowWeight F R p uv M X) ≤
      ((200*Real.exp 4)*W)*(2*z)^S.card*((S.card+ks.sum:ℕ):ℝ)^ks.length*(117/125:ℝ)^ks.sum := by
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let N := frozenNeighborhood F
  let z := pinActivityCap (Fintype.card V)
  let M := exactOutsideFullBudget A sym b Base
  let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
  let C := (200*Real.exp 4)*W
  have hW : 0≤W := Finset.sum_nonneg fun x _=>by unfold rowWeight; positivity
  have hz : 0≤z := by unfold z pinActivityCap; positivity
  have hC : 0≤C := by unfold C; positivity
  have hCN : (d:ℝ)*z≤(117/125:ℝ) := (actual_static_positive_pins_final A sym b Base
    (∅,∅) p d parity r uv hData hParity hZ hdLo hdHi hD hRoom hRoom').2
  have hPin (ps : List (List V)) (hps : ps∈forestAttachmentRoster N ks S) (c : V→Bool) :
      (∑ X∈cappedPinnedRows F uv d parity (forestPins S ps c),rowWeight F R p uv M X) ≤
        C*z^(S.card+ks.sum) := by
    have h := (actual_static_positive_pins_final A sym b Base (forestPins S ps c) p d parity r uv
      hData hParity hZ hdLo hdHi hD hRoom hRoom').1
    rw [forestPins_card N ks S ps hps c] at h
    exact h.trans_eq (by unfold C W F R M z; ring)
  have hCount : ((forestAttachmentRoster N ks S).card:ℝ)≤
      ((S.card+ks.sum:ℕ):ℝ)^ks.length*(d:ℝ)^ks.sum := by
    exact_mod_cast forestAttachmentRoster_count N d (frozenNeighborhood_degree_le A sym b d hD) ks S
  calc
    _ ≤ ∑ ps∈forestAttachmentRoster N ks S,∑ c∈forestColourRoster N S ps,C*z^(S.card+ks.sum) :=
      Finset.sum_le_sum fun ps hp=>Finset.sum_le_sum fun c _=>hPin ps hp c
    _ ≤ ∑ _ps∈forestAttachmentRoster N ks S,(2:ℝ)^S.card*(C*z^(S.card+ks.sum)) := by
      apply Finset.sum_le_sum
      intro ps hps
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast forestColour_card_le N ks S ps hps) (by positivity)
    _ ≤ (((S.card+ks.sum:ℕ):ℝ)^ks.length*(d:ℝ)^ks.sum)*((2:ℝ)^S.card*(C*z^(S.card+ks.sum))) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = C*(2*z)^S.card*((S.card+ks.sum:ℕ):ℝ)^ks.length*((d:ℝ)*z)^ks.sum := by
      rw [pow_add,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCN _) (by positivity)

end JSP960.BookPrivateCavity.SameM
