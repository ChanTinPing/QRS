module

public import ZigzagLowPlacementTail
public import ZigzagCrossResidueRows
@[expose] public section

/-! The charged large-occupancy tail of the lower product law. The
bound tolerates the exponential normalizing factors used in VII. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

set_option maxHeartbeats 1000000 in
theorem lowPlacement_large_window {x k b K : ℕ → ℕ} {cost : ℕ → ℝ} {a ζ q : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (hc : OrderAt x cost q) (ha : 1 < a) (zp : 0 < ζ) (ap : 2-a < ζ) (qp : q < ζ) :
    ∀ᶠ i in atTop, ∀ (X : Type) [DecidableEq X], ∀ (V : Finset X) (rows cols : Finset (Finset X)) (L : ℕ),
      V.card = x i → 4*b i*L ≤ x i →
      (∀ D ∈ rows, D ⊆ V) → (∀ D ∈ cols, D ⊆ V) →
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset X)).PairwiseDisjoint id → (cols : Set (Finset X)).PairwiseDisjoint id →
      ∀ (Ω : Finset (Equiv.Perm V)),
      (∀ σ ∈ Ω, K i ≤ cellOccupancy (activeCells V (fun j : rows => j.val) (fun j : cols => j.val) σ)) →
      (∀ σ ∈ Ω, cellOccupancy ((activeCells V (fun j : rows => j.val) (fun j : cols => j.val) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L) →
      exp (cost i) * (∑ σ ∈ Ω, lowPlacementWeight V rows cols (b i) (topTilt (x i) (k i) (b i)) σ) /
        (V.card.factorial:ℝ) ≤ exp (-(K i:ℝ)/(2*(b i:ℝ))) := by
  let β i := topTilt (x i) (k i) (b i)
  let F i := (K i:ℝ)/(2*(b i:ℝ))
  let R i := chargedResidualConstant*(b i:ℝ)^2
  let T i := exp 4*(2*((x i:ℝ)/(b i:ℝ))^2/expected (x i) (b i))
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hS : OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by
    simpa only [β,topTilt,show 2-a-1 = 1-a by ring] using hS.div hk
  have hF : OrderAt x F ζ := by
    simpa only [F,zero_add,sub_zero] using hK.div ((W 2 (by norm_num)).mul h.small)
  have hR : OrderAt x R 0 := by
    simpa only [R,mul_zero,zero_add] using
      (W chargedResidualConstant (by unfold chargedResidualConstant; positivity)).mul (h.small.nat 2)
  have hT : OrderAt x T (2-a) := by
    simpa only [T,zero_add,sub_zero,mul_one,Nat.cast_ofNat] using
      (W (exp 4) (exp_pos _)).mul (((W 2 (by norm_num)).mul ((X.div h.small).nat 2)).div h.amount)
  have sum := ((hc.add hR h.large).add hT h.large).smaller hF h.large (max_lt (max_lt qp zp) ap)
  filter_upwards [peak_geometry h,hβ.pos,hβ.smaller (W 1 zero_lt_one) h.large (by linarith),sum,
    residualChargedActivity_window h ha] with i hg βp βs budget act Y _ V rows cols L eq room rv cv rc cc rd cd Ω occ near
  obtain ⟨_,hb,hlt,_,rsq,_⟩ := hg
  have e := lowPlacement_large_le V rows cols hb (by rwa [eq]) (by rwa [eq]) rv cv rc cc rd cd βp.le Ω occ near
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have r := act Y V rows cols 0 L eq (by simp) room rv cv rc cc rd cd
  simp only [Nat.sub_zero] at r
  have top : exp (2*β i+2)*scaledPlacementTerm (x i) (b i) (b i) ≤ T i := by
    unfold T
    exact mul_le_mul (exp_le_exp.mpr (by linarith))
      (scaledPlacementTerm_cap_le (by omega) hlt rsq) (scaledPlacementTerm_nonneg _ _ _) (exp_pos _).le
  rw [eq]
  have hFneg : -(K i:ℝ)/(2*(b i:ℝ)) = -F i := by unfold F; ring
  rw [hFneg]
  have eK : -(K i:ℝ)/b i = -2*F i := by unfold F; ring
  rw [eK]
  change _ ≤ R i at r
  change cost i+R i+T i < F i at budget
  linarith only [r,top,budget]

theorem crossResidue_lowPlacement_large_window {x k b K : ℕ → ℕ} {cost : ℕ → ℝ} {a ζ q : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (hc : OrderAt x cost q) (ha : 1 < a) (zp : 0 < ζ) (ap : 2-a < ζ) (qp : q < ζ) :
    ∀ᶠ i in atTop, ∀ n (V : Block n) (rows cols : Finset (Block n)) (L : ℕ),
      V.card = x i → 4*b i*L ≤ x i →
      (∀ D ∈ cols, D ⊆ V) → (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Block n)).PairwiseDisjoint id → (cols : Set (Block n)).PairwiseDisjoint id →
      ∀ (Ω : Finset (Equiv.Perm V)),
      (∀ σ ∈ Ω, K i ≤ cellOccupancy (activeCells V (fun j : restrictRows V rows => j.val) (fun j : cols => j.val) σ)) →
      (∀ σ ∈ Ω, cellOccupancy ((activeCells V (fun j : restrictRows V rows => j.val) (fun j : cols => j.val) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L) →
      exp (cost i) * (∑ σ ∈ Ω, exp (2*topTilt (x i) (k i) (b i)*
        (topMatches V (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card)*
        (2:ℝ)^(internal rows ∩ internal (Slots.rename σ.symm cols)).card)/(V.card.factorial:ℝ) ≤
        exp (-(K i:ℝ)/(2*(b i:ℝ))) := by
  filter_upwards [lowPlacement_large_window h hk hK hc ha zp ap qp] with i tail n V rows cols L eq room cv rc cc rd cd Ω occ near
  have e := tail (Fin n) V (restrictRows V rows) cols L eq room (restrictRows_subset V rows) cv
    (restrictRows_card_le V rows rc) cc (restrictRows_disjoint V rows rd) cd Ω occ near
  unfold lowPlacementWeight at e
  simp_rw [crossResidue_topMatches V rows cols cv rc,← crossResidue_cellPairCount V rows cols cv rd cd] at e
  exact e

end Response.Zigzag.Replica.FibreRepair
