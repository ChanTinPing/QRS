module

public import ZigzagHighLargeOccupancyWindow
@[expose] public section

/-! The complete sparse placement contribution on one common
residue. The three disjoint ranges use the actual permutations. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

set_option maxHeartbeats 1200000 in
theorem highSparsePlacement_window {x k b J K L : ℕ → ℕ} {δ ζ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (δhigh : δ < 1)
    (zp : 0 < ζ) (ζlow : 1-2*δ < ζ) (ζhigh : ζ < δ) (zhalf : ζ < 1/2) (ep : 0 < ε)
    (Jroom : ∀ᶠ i in atTop, 10*topPoissonMean (x i) (k i) (b i) ≤ J i)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i))))),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ σ ∈ Ω, highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ 1+ε := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let A i := (range (k i+1)).filter (fun j => 4*b i*(b i*j) ≤ x i ∧ (j:ℝ) ≤ 10*S i)
  let B i := (range (k i+1)).filter (fun j => 4*b i*(b i*j) ≤ x i ∧ 10*S i < (j:ℝ))
  have hS := topPoissonMean_order h hk
  have kroom := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<20)).mul hS).smaller hk h.large (by linarith)
  have xroom := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul ((h.small.mul hJ).add hK h.large)).smaller
    (OrderAt.base h.large) h.large (by simp only [zero_add]; exact max_lt (by linarith) (by linarith))
  have sA : ∀ᶠ i in atTop, ∀ j ∈ A i, j ≤ J i ∧ 2*j ≤ k i ∧
      2*(b i*j+K i) ≤ x i ∧ (j:ℝ) ≤ 10*S i := by
    filter_upwards [Jroom,kroom,xroom] with i jr kr xr j hj
    obtain ⟨_,_,cap⟩ := mem_filter.mp hj
    have jJ : j ≤ J i := Nat.cast_le.mp (cap.trans jr)
    have jk : 2*j ≤ k i := by
      have e : (2:ℝ)*j ≤ k i := by linarith only [cap,kr]
      exact_mod_cast e
    have e : 2*(b i*J i+K i) ≤ x i := by exact_mod_cast xr.le
    exact ⟨jJ,jk,(Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ jJ) _)).trans e,cap⟩
  have sB : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ B i,
      j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ 10*S i ≤ j := by
    filter_upwards [Lroom] with i hl
    refine ⟨hl,fun j hj => ?_⟩
    obtain ⟨jr,h,c⟩ := mem_filter.mp hj
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp jr),h,c.le⟩
  have sA' : ∀ᶠ i in atTop, 4*b i*L i ≤ x i ∧ ∀ j ∈ A i,
      j ≤ J i ∧ j ≤ k i ∧ 4*b i*(b i*j) ≤ x i ∧ (j:ℝ) ≤ 10*S i := by
    filter_upwards [Lroom,sA] with i hl ha
    refine ⟨hl,fun j hj => ?_⟩
    obtain ⟨jr,h,c⟩ := mem_filter.mp hj
    exact ⟨(ha j hj).1,Nat.lt_succ_iff.mp (mem_range.mp jr),h,c⟩
  have small := highSparsePlacement_small_window h hk hJ hK phase ζhigh zhalf (show 0 < ε/3 by positivity) sA
  have big₁ := highSparsePlacement_largeMatch_window h hk phase δhigh (show 0 < ε/3 by positivity) sB
  have big₂ := highSparsePlacement_largeOccupancy_window h hk hJ hK phase zp ζlow (show 0 < ε/3 by positivity) sA'
  filter_upwards [small,big₁,big₂] with
    i sm lg₁ lg₂ rows cols rcap ccap rdis cdis rk ck Ω sparse large
  let V : Finset (Fin (x i)) := univ
  let j (σ : Equiv.Perm V) := (topMatches V (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card
  let u (σ : Equiv.Perm V) := cellOccupancy (remainingCells V rows cols (b i) σ)
  let f (σ : Equiv.Perm V) := highPlacementWeight V rows cols (k i) (b i) σ
  let Z := exp (-placementEdgeExponent V rows cols)
  let d := ((x i).factorial:ℝ)
  let keep (σ : Equiv.Perm V) := (j σ:ℝ) ≤ 10*S i
  let Ws := (Ω.filter keep).filter (fun σ => u σ ≤ K i)
  let W₁ := Ω.filter (fun σ => ¬ keep σ)
  let W₂ := (Ω.filter keep).filter (fun σ => ¬ u σ ≤ K i)
  have ja (σ : Equiv.Perm V) (hσ : σ ∈ Ω) : j σ ∈ range (k i+1) := by
    have bound := card_le_card (filter_subset (fun D => D.image (Slots.move σ) ∈ topBlocks cols (b i)) (topBlocks rows (b i)))
    change j σ ≤ (topBlocks rows (b i)).card at bound
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (bound.trans_eq rk))
  have ma (W : Finset (Equiv.Perm V)) (sW : W ⊆ Ω.filter keep) : ∀ σ ∈ W, j σ ∈ A i := by
    intro σ hs
    obtain ⟨hΩ,h⟩ := mem_filter.mp (sW hs)
    exact mem_filter.mpr ⟨ja σ hΩ,sparse σ hΩ,h⟩
  have mb : ∀ σ ∈ W₁, j σ ∈ B i := by
    intro σ hs
    obtain ⟨hΩ,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨ja σ hΩ,sparse σ hΩ,lt_of_not_ge h⟩
  let fibre (W : Finset (Equiv.Perm V)) (a : ℕ) := W.filter (fun σ => j σ = a)
  have eqSum (W : Finset (Equiv.Perm V)) (D : Finset ℕ) (sub : ∀ σ ∈ W, j σ ∈ D) :
      (∑ a ∈ D, ∑ σ ∈ fibre W a, f σ) = ∑ σ ∈ W, f σ :=
    sum_fiberwise_of_maps_to sub f
  have Bs := sm rows cols rcap ccap rdis cdis rk ck (fibre Ws)
    (fun a _ σ hs => (mem_filter.mp hs).2) (fun a _ σ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
  have B₁ := lg₁ rows cols rcap ccap rdis cdis rk ck (fibre W₁)
    (fun a _ σ hs => (mem_filter.mp hs).2) (fun a _ σ hs => large σ (mem_filter.mp (mem_filter.mp hs).1).1)
  have B₂ := lg₂ rows cols rcap ccap rdis cdis rk ck (fibre W₂)
    (fun a _ σ hs => (mem_filter.mp hs).2)
    (fun a _ σ hs => large σ (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1)
    (fun a _ σ hs => (Nat.lt_of_not_ge (mem_filter.mp (mem_filter.mp hs).1).2).le)
  change Z*(∑ a ∈ A i, ∑ σ ∈ fibre Ws a, f σ)/d ≤ _ at Bs
  change Z*(∑ a ∈ B i, ∑ σ ∈ fibre W₁ a, f σ)/d ≤ _ at B₁
  change Z*(∑ a ∈ A i, ∑ σ ∈ fibre W₂ a, f σ)/d ≤ _ at B₂
  rw [eqSum Ws _ (ma _ (filter_subset _ _))] at Bs
  rw [eqSum W₁ _ mb] at B₁
  rw [eqSum W₂ _ (ma _ (filter_subset _ _))] at B₂
  have es := sum_filter_add_sum_filter_not (Ω.filter keep) (fun σ => u σ ≤ K i) f
  have e₁ := sum_filter_add_sum_filter_not Ω keep f
  change (∑ σ ∈ Ws, f σ)+(∑ σ ∈ W₂, f σ) = _ at es
  change _+(∑ σ ∈ W₁, f σ) = _ at e₁
  rw [← es] at e₁
  change Z*(∑ σ ∈ Ω, f σ)/d ≤ _
  rw [← e₁,mul_add,mul_add,add_div,add_div]
  linarith only [Bs,B₁,B₂]

end Response.Zigzag.Replica.FibreRepair
