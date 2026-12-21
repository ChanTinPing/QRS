module

public import ZigzagLowSamePairWindow
public import ZigzagLowTailWindow
@[expose] public section

/-! The lower same-residue sparse permutation average under the
actual product graph, normalized by the actual first moments. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

set_option maxHeartbeats 1450000 in
theorem lowRelativeSparse_phase {x k b L : ℕ → ℕ} {a ε : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (ha : 3/2 < a) (ep : 0 < ε)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Block (x i))) (f : ℕ),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Block (x i))).PairwiseDisjoint id → (cols : Set (Block (x i))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      (internal rows).card = f → (internal cols).card = f →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, cellOccupancy ((activeCells (univ : Finset (Fin (x i)))
        (fun j : rows => j.val) (fun j : cols => j.val) σ).filter (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      let W (P : Finset (Block (x i))) (G : Graph (x i)) :=
        (lowMarkedTerm (b:=b i) (k:=k i) P 1).weight (fun U => inside U.val) G
      (∑ σ ∈ Ω, let Q := Slots.rename σ.symm cols
        finiteMean (fun G => W rows G*W Q G)/(finiteMean (W rows)*finiteMean (W Q)))/((x i).factorial:ℝ) ≤ 1+ε := by
  obtain ⟨ζ,ζlo,ζhi⟩ := exists_between (show max 0 (2-a) < (1/2:ℝ) from max_lt (by norm_num) (by linarith))
  have zp : 0 < ζ := (le_max_left ..).trans_lt ζlo
  have ζh : 2-a < ζ := (le_max_right ..).trans_lt ζlo
  let K i := ⌊(x i:ℝ)^ζ⌋₊
  let X := OrderAt.base h.large
  let W (c : ℝ) (p : 0 < c) := OrderAt.fixed h.large p
  have hK : OrderAt x (fun i => (K i:ℝ)) ζ := by
    have o := X.power ζ
    rw [mul_one] at o
    exact o.round_down zp h.large
  let ω := log ((1+ε/2)/(1+ε/4))/2
  let η := min ω (1/2:ℝ)
  have ηp : 0 < η := lt_min (div_pos (log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))) (by norm_num)) (by norm_num)
  have expsmall : exp (2*η)*(1+ε/4) ≤ 1+ε/2 := by
    have u : 2*η ≤ 2*ω := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr u) (by positivity)).trans_eq ?_
    rw [show 2*ω = log ((1+ε/2)/(1+ε/4)) by unfold ω; ring,exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]
  let C i := 8*(b i:ℝ)^2+1
  have hC : OrderAt x C 0 := by
    simpa only [C,mul_zero,zero_add,max_self] using (((W 8 (by norm_num)).mul (h.small.nat 2)).add (W 1 zero_lt_one) h.large)
  let F i := (K i:ℝ)/(2*(b i:ℝ))
  have hF : OrderAt x F ζ := by
    simpa only [F,zero_add,sub_zero] using hK.div ((W 2 (by norm_num)).mul h.small)
  have expzero : Tendsto (fun i => exp (-F i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_one_mul] using tendsto_exp_atBot.comp
      ((tendsto_order_positive hF h.large zp).const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  have charges := ((((W 8 (by norm_num)).mul (h.small.nat 2)).mul hK).div X).smaller (W η ηp) h.large
    (by norm_num; linarith)
  have pl := lowPlacement_small_window h hk hK ha ζhi (show 0 < ε/4 by positivity)
  have tail := lowPlacement_large_window h hk hK hC (by linarith) zp ζh zp
  have pair := lowSamePairWindow h hk ha ηp
  filter_upwards [peak_geometry h,Lroom,pair,pl,tail,charges,expzero.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with
    i geo room pair pl tail charge error rows cols f rcap ccap rd cd rk ck rf cf Ω near
  intro weight
  let V := (univ : Finset (Fin (x i)))
  let A (σ : Equiv.Perm V) := activeCells V (fun j : rows => j.val) (fun j : cols => j.val) σ
  let g (σ : Equiv.Perm V) := cellPairCount (A σ)
  let Ω₁ := Ω.filter (fun σ => cellOccupancy (A σ) ≤ K i)
  let Ω₂ := Ω.filter (fun σ => ¬ cellOccupancy (A σ) ≤ K i)
  let B := (f:ℝ)^2/(ER.pairs (x i)).card
  let S := topPoissonMean (x i) (k i) (b i)
  let T := 2*(f:ℝ)/(ER.pairs (x i)).card
  let shape := placementEdgeExponent V rows cols
  let U (σ : Equiv.Perm V) := lowPlacementWeight V rows cols (b i) (topTilt (x i) (k i) (b i)) σ
  let R (σ : Equiv.Perm V) :=
    let Q := Slots.rename σ.symm cols
    finiteMean (fun G => weight rows G*weight Q G)/(finiteMean (weight rows)*finiteMean (weight Q))
  have xV : V.card = x i := by simp [V]
  have x2 : 2 ≤ x i := by omega
  have fbound := internal_card_bound rd rcap
  rw [rf] at fbound
  have Tbound : T ≤ 8*((b i:ℝ)/(x i:ℝ)) := highEdgeTilt_le x2 fbound
  have Tn : 0 ≤ T := by unfold T; positivity
  have shapeB : shape ≤ B := placementEdgeExponent_le_forced x2 rows cols rd cd rf cf
  have Un (σ : Equiv.Perm V) : 0 ≤ U σ := by unfold U lowPlacementWeight; positivity
  have common (σ : Equiv.Perm V) : (internal rows ∩ internal (Slots.rename σ.symm cols)).card = g σ :=
    placement_common_edges V rows cols (fun D _ => subset_univ D) rd cd σ
  have point (σ : Equiv.Perm V) : R σ ≤ exp (-B-S+T*g σ+η)*U σ := by
    let Q := Slots.rename σ.symm cols
    have Qd := rename_pairwiseDisjoint V cols σ.symm cd
    have Qc (D : Block (x i)) (hD : D ∈ Q) : D.card ≤ b i := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
      rw [card_image_of_injective _ (Slots.move σ.symm).injective]
      exact ccap A hA
    have Qk : (topBlocks Q (b i)).card = k i := by
      unfold Q
      rw [topBlocks_rename,rename_card V _ σ.symm,ck]
    have Qf : (internal Q).card = f := (internal_rename_card cols σ.symm cd).trans cf
    have e := pair rows Q f rd Qd rcap Qc rf Qf rk Qk
    dsimp only at e
    rw [neg_div] at e
    change R σ ≤ (2:ℝ)^((internal rows ∩ internal Q).card)*exp (-B-S+T*((internal rows ∩ internal Q).card:ℝ)+
      2*topTilt (x i) (k i) (b i)*((topBlocks rows (b i) ∩ topBlocks Q (b i)).card:ℝ)+η) at e
    unfold Q at e
    rw [common σ,topBlocks_rename,← topMatches_eq_inter_rename V] at e
    unfold U lowPlacementWeight
    refine e.trans_eq ?_
    unfold g A
    rw [← mul_assoc,← exp_add,mul_comm ((2:ℝ)^_),add_right_comm]
  have capCells (σ : Equiv.Perm V) (c : CellWitness rows cols (Fin (x i))) (hc : c ∈ A σ) :
      (cellVertices c).card ≤ b i := by
    have e := (cellCatalogue_mem V _ c).mp (mem_filter.mp hc).1
    exact (card_le_card (e.1.trans inter_subset_left)).trans (rcap _ (cellRow c).property)
  have smallCharge (σ : Equiv.Perm V) (hσ : σ ∈ Ω₁) : T*g σ ≤ η := by
    have g1 := cellPairCount_le_width (A σ) (b i) (capCells σ)
    have g2 := g1.trans (Nat.mul_le_mul_left _ (mem_filter.mp hσ).2)
    have b2 : (g σ:ℝ) ≤ (b i:ℝ)*(K i:ℝ) := by exact_mod_cast g2
    exact (mul_le_mul Tbound b2 (by positivity) (by positivity)).trans
      (show 8*((b i:ℝ)/(x i:ℝ))*((b i:ℝ)*K i) ≤ η by
        convert charge.le using 1; ring)
  have largeCharge (σ : Equiv.Perm V) : T*g σ ≤ 8*(b i:ℝ)^2 := by
    have g1 : (g σ:ℝ) ≤ f := by rw [← common σ,← rf]; exact_mod_cast card_le_card inter_subset_left
    have e := mul_le_mul Tbound (g1.trans fbound) (by positivity) (by positivity)
    refine e.trans_eq ?_
    have xp : 0 < (x i:ℝ) := by exact_mod_cast geo.1
    field_simp
  have main := pl (Fin (x i)) V rows cols xV (fun D _ => subset_univ D) (fun D _ => subset_univ D)
    rcap ccap rd cd rk ck Ω₁ (fun σ hσ => (mem_filter.mp hσ).2)
  have later := tail (Fin (x i)) V rows cols (L i) xV room (fun D _ => subset_univ D) (fun D _ => subset_univ D)
    rcap ccap rd cd Ω₂ (fun σ hσ => (Nat.lt_of_not_ge (mem_filter.mp hσ).2).le) (fun σ hσ => near σ (mem_filter.mp hσ).1)
  rw [xV,neg_div] at later
  have m : (∑ σ ∈ Ω₁, R σ)/((x i).factorial:ℝ) ≤ 1+ε/2 := by
    have e (σ : Equiv.Perm V) (hσ : σ ∈ Ω₁) : R σ ≤ exp (2*η)*(exp (-shape-S)*U σ) := by
      rw [← mul_assoc,← exp_add]
      refine (point σ).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (Un σ))
      linarith only [shapeB,smallCharge σ hσ]
    change exp (-shape-S)*(∑ σ ∈ Ω₁, U σ)/(V.card.factorial:ℝ) ≤ _ at main
    rw [xV] at main
    refine (div_le_div_of_nonneg_right (sum_le_sum e) (by positivity)).trans ?_
    rw [← mul_sum,← mul_sum,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left main (exp_pos _).le).trans expsmall
  have t : (∑ σ ∈ Ω₂, R σ)/((x i).factorial:ℝ) ≤ ε/2 := by
    have e (σ : Equiv.Perm V) (_ : σ ∈ Ω₂) : R σ ≤ exp (C i)*U σ := by
      refine (point σ).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (Un σ))
      have Bn : 0 ≤ B := by unfold B; positivity
      have Sn : 0 ≤ S := by unfold S topPoissonMean; positivity
      have hη : η ≤ 1 := (min_le_right ..).trans (by norm_num)
      unfold C
      linarith only [Bn,Sn,largeCharge σ,hη]
    refine (div_le_div_of_nonneg_right (sum_le_sum e) (by positivity)).trans ?_
    rw [← mul_sum]
    exact later.trans error.le
  change (∑ σ ∈ Ω, R σ)/((x i).factorial:ℝ) ≤ _
  have split : (∑ σ ∈ Ω₁, R σ)+(∑ σ ∈ Ω₂, R σ) = ∑ σ ∈ Ω, R σ := sum_filter_add_sum_filter_not _ _ _
  rw [← split,add_div]
  linarith only [m,t]

end Response.Zigzag.Replica.FibreRepair
