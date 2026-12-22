module

public import BookPrivateCavitySameMStaticChordPins
public import BookPrivateCavitySameMStaticPhysicalSeparation
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology

/-- Uniform finite-length summation: the cutoff does not depend on the number of
vertices, current root pair, graph, or mask. -/
theorem physical_path_tail_sum (w : ℕ→ℝ) (C β : ℝ) (hC : 0≤C) (hβ₀ : 0≤β) (hβ₁ : β<1)
    (L K : ℕ) (hw : ∀ k∈Finset.Ico L K,w k≤C*β^k) :
    (∑ k∈Finset.Ico L K,w k)≤C*(β^L/(1-β)) := by
  calc
    _ ≤ ∑ k∈Finset.Ico L K,C*β^k := Finset.sum_le_sum hw
    _ = C*(∑ k∈Finset.Ico L K,β^k) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hβ₀ hβ₁) hC

theorem switch_path_tail_scale_vanish (C : ℝ) :
    Tendsto (fun L : ℕ=>C*((117/125:ℝ)^L/(1-117/125))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤117/125) (by norm_num : (117/125:ℝ)<1)
  simpa only [zero_div,mul_zero] using (h.div_const (1-(117/125:ℝ))).const_mul C

theorem switch_path_tail_arbitrarily_small (C : ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ L ≥ 2, ∀ K,∀ w : ℕ→ℝ,
      0≤C → (∀ k∈Finset.Ico L K,w k≤C*(117/125:ℝ)^k) →
        (∑ k∈Finset.Ico L K,w k)<ε := by
  have hE : ∀ᶠ L : ℕ in atTop, C*((117/125:ℝ)^L/(1-117/125))<ε :=
    (switch_path_tail_scale_vanish C).eventually (gt_mem_nhds hε)
  obtain ⟨L,hL,hEL⟩ := ((eventually_ge_atTop (2:ℕ)).and hE).exists
  exact ⟨L,hL,fun K w hC hw=>(physical_path_tail_sum w C (117/125) hC
    (by norm_num) (by norm_num) L K hw).trans_lt hEL⟩

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Sum the positive-switch chord bound over all remaining lengths in the actual
truncated exterior kernel. The trace budget is taken from the common physical graph. -/
theorem actual_chord_mass_tail (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (L K : ℕ) (c : Bool) (T : ℝ) (hT : 0≤T)
    (hTrace : ∀ k∈Finset.Ico L K, ((Matrix.trace (frozenAdjMatrix
        (frozenNeighborhood (fullExposedEdges A sym b)) ^ (k+2)) : ℕ) : ℝ)≤T*(d:ℝ)^(k+2)) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    let W := ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X
    (∑ k∈Finset.Ico L K,∑ x,∑ q∈closedChordWitness (frozenNeighborhood F) k x,
      if q.1.Nodup then
        ∑ X∈cappedPinnedRows F uv d parity (listAlternatingPins k (q.1,c)),rowWeight F R p uv M X
      else 0) ≤ ((200*Real.exp 4)*W)*T*(d:ℝ)^2*z*((117/125:ℝ)^L/(1-117/125)) := by
  dsimp only
  let F := fullExposedEdges A sym b
  let z := pinActivityCap (Fintype.card V)
  let W := ∑ X∈cappedRowStates F uv d parity,
    rowWeight F (fullMaskedEdges b) p uv (exactOutsideFullBudget A sym b Base) X
  have hW : 0≤W := Finset.sum_nonneg fun x _=>by unfold rowWeight; positivity
  have hz : 0≤z := by unfold z pinActivityCap; positivity
  apply physical_path_tail_sum _ _ (117/125) (by positivity) (by norm_num) (by norm_num)
  intro k hk
  exact actual_alternating_chord_mass_sum A sym b Base p d parity r uv hData hParity hZ hdLo hdHi hD
    hRoom hRoom' k c T hT (hTrace k hk)

end JSP960.BookPrivateCavity.SameM
