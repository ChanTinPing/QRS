module

public import ZigzagHighPairRatio
public import ZigzagSparseEdgeCharge
@[expose] public section

/-! The high-side sparse two-placement graph moment in the true
centered graph law, normalized by the square of the single mean
benchmark. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

theorem topBlocks_rename {x b : ℕ} {V : Finset (Fin x)} (P : Finset (Block x)) (σ : Equiv.Perm V) :
    topBlocks (Slots.rename σ P) b = Slots.rename σ (topBlocks P b) := by
  ext D
  constructor
  · intro h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hp
    rw [card_image_of_injective _ (Slots.move σ).injective] at he
    exact mem_image.mpr ⟨E,mem_filter.mpr ⟨hE,he⟩,rfl⟩
  · intro h
    obtain ⟨E,hE,rfl⟩ := mem_image.mp h
    obtain ⟨hp,he⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_image.mpr ⟨E,hp,rfl⟩,?_⟩
    rwa [card_image_of_injective _ (Slots.move σ).injective]

theorem internal_rename_card {x : ℕ} {V : Finset (Fin x)} (P : Finset (Block x)) (σ : Equiv.Perm V)
    (pd : (P : Set (Block x)).PairwiseDisjoint id) :
    (internal (Slots.rename σ P)).card = (internal P).card := by
  rw [← pairColumns_eq_internal _ (rename_pairwiseDisjoint V P σ pd),← pairColumns_eq_internal _ pd]
  unfold pairColumns
  rw [← attach_eq_univ,← attach_eq_univ,sum_attach _ (fun D : Block x => D.card.choose 2),sum_attach _ (fun D : Block x => D.card.choose 2)]
  unfold Slots.rename
  rw [sum_image (fun _ _ _ _ e => Slots.block_inj σ e)]
  exact sum_congr rfl (fun D _ => by rw [card_image_of_injective _ (Slots.move σ).injective])

set_option maxHeartbeats 1200000 in
theorem highSparseGraphPair_window {x k b J K L : ℕ → ℕ} {δ ζ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (δhigh : δ < 1)
    (zp : 0 < ζ) (ζlow : 1-2*δ < ζ) (ζhigh : ζ < δ) (zhalf : ζ < 1/2) (ep : 0 < ε)
    (Jroom : ∀ᶠ i in atTop, 10*topPoissonMean (x i) (k i) (b i) ≤ J i)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Block (x i))) (f : ℕ),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Block (x i))).PairwiseDisjoint id → (cols : Set (Block (x i))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      (internal rows).card = f → (internal cols).card = f →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      let T := 2*(f:ℝ)/(ER.pairs (x i)).card
      (∑ σ ∈ Ω, highPairGraphAverage (k:=k i) (b:=b i) rows (Slots.rename σ.symm cols) T /
        (highGraphSingleBenchmark (x i) (k i) (b i) f)^2)/((x i).factorial:ℝ) ≤ 1+ε := by
  let α := log ((1+ε)/(1+ε/2))
  have αp : 0 < α := by unfold α; exact log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  have αM : exp α*(1+ε/2) = 1+ε := by unfold α; rw [exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]
  obtain ⟨η,ηp,placements⟩ := highSparsePlacement_charge_window h hk hJ hK phase δhigh zp ζlow ζhigh zhalf
    (show 0 < ε/2 by positivity) (show (0:ℝ) ≤ 8 by norm_num) Jroom Lroom
  let Θ i := 8*((b i:ℝ)/(x i:ℝ))
  have hΘ : OrderAt x Θ (-1) := by
    simpa only [Θ,zero_sub,zero_add] using
      (OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)).mul (h.small.div (OrderAt.base h.large))
  have graph := highPairGraphMass_window h hk hΘ (by linarith) αp
  have geo := highSparse_edgeCharge_window h hJ hK (by linarith) (by linarith) ηp
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  filter_upwards [peak_geometry h,Jroom,graph,placements,geo,β] with
    i geom jr gp pl ge βs rows cols f rcap ccap rdis cdis rk ck rf cf Ω sparse large
  intro T
  let V : Finset (Fin (x i)) := univ
  let g (σ : Equiv.Perm V) :=
    cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ)
  let cost (σ : Equiv.Perm V) := T*g σ
  let F (σ : Equiv.Perm V) := highPlacementWeight V rows cols (k i) (b i) σ
  let e := placementEdgeExponent V rows cols
  let Z := highGraphSingleBenchmark (x i) (k i) (b i) f
  have fbound := internal_card_bound rdis rcap
  rw [rf] at fbound
  have xp : (0:ℝ) < x i := by exact_mod_cast geom.1
  have hp : 2 ≤ x i := by omega
  have np : 0 < (ER.pairs (x i)).card := by
    have n := (by positivity : 0 < (x i:ℝ)^2/4).trans_le (pair_count_lower hp)
    exact_mod_cast n
  have Tcap : |T| ≤ Θ i := by
    rw [abs_of_nonneg (by unfold T; positivity)]
    exact highEdgeTilt_le hp fbound
  have charge := pl rows cols rcap ccap rdis cdis rk ck Ω cost sparse large
    (fun σ _ => (ge rows cols f σ rdis cdis rcap ccap rf).1) (fun σ _ hj hK' =>
      (ge rows cols f σ rdis cdis rcap ccap rf).2 (Nat.cast_le.mp (hj.trans jr)) hK')
  have ebound := placementEdgeExponent_le_forced hp rows cols rdis cdis rf cf
  have point (σ : Equiv.Perm V) :
      highPairGraphAverage (k:=k i) (b:=b i) rows (Slots.rename σ.symm cols) T/Z^2 ≤
        exp α*(exp (-e)*(exp (cost σ)*F σ)) := by
    let Q := Slots.rename σ.symm cols
    have Qd := rename_pairwiseDisjoint V cols σ.symm cdis
    have Qc (D : Block (x i)) (hD : D ∈ Q) : D.card ≤ b i := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
      rw [card_image_of_injective _ (Slots.move σ.symm).injective]
      exact ccap A hA
    have Qf : (internal Q).card = f := (internal_rename_card cols σ.symm cdis).trans cf
    have qr := highPairGraph_ratio (k:=k i) (b:=b i) (by omega) rows Q rf Qf np α
      (fun a => gp rows Q T a rdis Qd rcap Qc Tcap)
    refine qr.trans ?_
    have E : (internal rows ∩ internal Q).card = g σ :=
      placement_common_edges V rows cols (fun D _ => subset_univ D) rdis cdis σ
    rw [E,topBlocks_rename]
    have nn : 0 ≤ highPairMarkRatio (topBlocks rows (b i) ∪ Slots.rename σ.symm (topBlocks cols (b i))) (k i) (b i) := by
      unfold highPairMarkRatio highMarkedMass
      exact div_nonneg (highMarkMean_exp_pos (by omega) _).le (pow_pos (sub_pos.mpr βs) _).le
    unfold F highPlacementWeight
    calc
      _ ≤ (2:ℝ)^(g σ)*exp (-e+cost σ+α)*
          highPairMarkRatio (topBlocks rows (b i) ∪ Slots.rename σ.symm (topBlocks cols (b i))) (k i) (b i) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) nn
        change -(f:ℝ)^2/(ER.pairs (x i)).card+T*g σ+α ≤ -e+T*g σ+α
        have ee : e ≤ (f:ℝ)^2/(ER.pairs (x i)).card := ebound
        rw [neg_div]
        exact add_le_add_left (add_le_add_left (neg_le_neg ee) _) _
      _ = _ := by rw [exp_add,exp_add]; ring
  have e₁ := div_le_div_of_nonneg_right (sum_le_sum (s:=Ω) (fun σ _ => point σ)) (show 0 ≤ ((x i).factorial:ℝ) by positivity)
  change _ ≤ 1+ε
  refine e₁.trans ?_
  rw [← mul_sum,mul_div_assoc (exp α),← mul_sum]
  exact (mul_le_mul_of_nonneg_left charge (exp_pos _).le).trans_eq αM

end Response.Zigzag.Replica.FibreRepair
