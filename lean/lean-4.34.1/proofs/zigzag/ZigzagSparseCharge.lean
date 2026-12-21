module

public import ZigzagHighSparsePlacement
@[expose] public section

/-! Stability of the sparse placement window under the actual
edge correction. The correction may be logarithmic on the tails. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem highPlacementWeight_nonneg {x b k : ℕ} (V : Finset (Fin x)) (rows cols : Finset (Finset (Fin x)))
    (hb : 0 < b) (σ : Equiv.Perm V) : 0 ≤ highPlacementWeight V rows cols k b σ := by
  unfold highPlacementWeight highPairMarkRatio highMarkedMass
  have p : 0 ≤ markMean (vertexMarkProductMass (4*b))
      (fun a => exp (highMarkedExponent (topBlocks rows b ∪ Slots.rename σ.symm (topBlocks cols b)) k b a)) :=
    (highMarkMean_exp_pos hb _).le
  have d : 0 ≤ (1-topTilt x k b)^(2*k) := by rw [Nat.mul_comm,pow_mul]; exact sq_nonneg _
  exact mul_nonneg (by positivity) (div_nonneg p d)

set_option maxHeartbeats 1200000 in
theorem highSparsePlacement_charge_window {x k b J K L : ℕ → ℕ} {δ ζ ε D : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hJ : OrderAt x (fun i => (J i:ℝ)) (1-δ)) (hK : OrderAt x (fun i => (K i:ℝ)) ζ)
    (phase : 1/3 < δ) (δhigh : δ < 1)
    (zp : 0 < ζ) (ζlow : 1-2*δ < ζ) (ζhigh : ζ < δ) (zhalf : ζ < 1/2) (ep : 0 < ε)
    (Dn : 0 ≤ D)
    (Jroom : ∀ᶠ i in atTop, 10*topPoissonMean (x i) (k i) (b i) ≤ J i)
    (Lroom : ∀ᶠ i in atTop, 4*b i*L i ≤ x i) :
    ∃ η : ℝ, 0 < η ∧
    ∀ᶠ i in atTop, ∀ (rows cols : Finset (Finset (Fin (x i)))),
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (cols : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : Finset (Equiv.Perm (univ : Finset (Fin (x i)))))
      (cost : Equiv.Perm (univ : Finset (Fin (x i))) → ℝ),
      (∀ σ ∈ Ω, 4*b i*(b i*(topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card) ≤ x i) →
      (∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols (b i) σ).filter
        (fun c => 4*b i < 5*(cellVertices c).card)) ≤ L i) →
      (∀ σ ∈ Ω, cost σ ≤ D*(b i:ℝ)^2) →
      (∀ σ ∈ Ω, ((topMatches univ (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card:ℝ) ≤
        10*topPoissonMean (x i) (k i) (b i) → cellOccupancy (remainingCells univ rows cols (b i) σ) ≤ K i →
        cost σ ≤ η) →
      exp (-placementEdgeExponent univ rows cols) *
        (∑ σ ∈ Ω, exp (cost σ)*highPlacementWeight univ rows cols (k i) (b i) σ)/((x i).factorial:ℝ) ≤ 1+ε := by
  let η := log ((1+ε/2)/(1+ε/4))
  have ηp : 0 < η := by
    unfold η
    apply log_pos
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have ηmult : exp η*(1+ε/4) = 1+ε/2 := by
    unfold η
    rw [exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨η,ηp,?_⟩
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
  have small := highSparsePlacement_small_window h hk hJ hK phase ζhigh zhalf (show 0 < ε/4 by positivity) sA
  have big₁ := highSparsePlacement_largeMatch_charged_window h hk phase δhigh (show 0 < ε/4 by positivity) Dn sB
  have big₂ := highSparsePlacement_largeOccupancy_charged_window h hk hJ hK phase zp ζlow (show 0 < ε/4 by positivity) Dn sA'
  have bpos : ∀ᶠ i in atTop, 0 < b i := (peak_geometry h).mono (fun i p => by have hb := p.2.1; omega)
  filter_upwards [bpos,small,big₁,big₂] with
    i bp sm lg₁ lg₂ rows cols rcap ccap rdis cdis rk ck Ω cost sparse large hg hs
  let V : Finset (Fin (x i)) := univ
  let j (σ : Equiv.Perm V) := (topMatches V (topBlocks rows (b i)) (topBlocks cols (b i)) σ).card
  let u (σ : Equiv.Perm V) := cellOccupancy (remainingCells V rows cols (b i) σ)
  let f (σ : Equiv.Perm V) := highPlacementWeight V rows cols (k i) (b i) σ
  let F (σ : Equiv.Perm V) := exp (cost σ)*f σ
  let e := placementEdgeExponent V rows cols
  let Z := exp (-e)
  let d := ((x i).factorial:ℝ)
  let keep (σ : Equiv.Perm V) := (j σ:ℝ) ≤ 10*S i
  let Ws := (Ω.filter keep).filter (fun σ => u σ ≤ K i)
  let W₁ := Ω.filter (fun σ => ¬ keep σ)
  let W₂ := (Ω.filter keep).filter (fun σ => ¬ u σ ≤ K i)
  have ja (σ : Equiv.Perm V) : j σ ∈ range (k i+1) := by
    have bound := card_le_card (filter_subset (fun D => D.image (Slots.move σ) ∈ topBlocks cols (b i)) (topBlocks rows (b i)))
    change j σ ≤ (topBlocks rows (b i)).card at bound
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (bound.trans_eq rk))
  have ma (W : Finset (Equiv.Perm V)) (sW : W ⊆ Ω.filter keep) : ∀ σ ∈ W, j σ ∈ A i := by
    intro σ hσ
    obtain ⟨hΩ,h⟩ := mem_filter.mp (sW hσ)
    exact mem_filter.mpr ⟨ja σ,sparse σ hΩ,h⟩
  have mb : ∀ σ ∈ W₁, j σ ∈ B i := by
    intro σ hσ
    obtain ⟨hΩ,h⟩ := mem_filter.mp hσ
    exact mem_filter.mpr ⟨ja σ,sparse σ hΩ,lt_of_not_ge h⟩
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
  change exp (-e+D*(b i:ℝ)^2)*(∑ a ∈ B i, ∑ σ ∈ fibre W₁ a, f σ)/d ≤ _ at B₁
  change exp (-e+D*(b i:ℝ)^2)*(∑ a ∈ A i, ∑ σ ∈ fibre W₂ a, f σ)/d ≤ _ at B₂
  rw [eqSum Ws _ (ma _ (filter_subset _ _))] at Bs
  rw [eqSum W₁ _ mb] at B₁
  rw [eqSum W₂ _ (ma _ (filter_subset _ _))] at B₂
  have aux (W : Finset (Equiv.Perm V)) (c : ℝ) (p : ∀ σ ∈ W, cost σ ≤ c) :
      Z*(∑ σ ∈ W, F σ)/d ≤ exp (-e+c)*(∑ σ ∈ W, f σ)/d := by
    rw [exp_add,show exp (-e) = Z from rfl,mul_assoc]
    apply div_le_div_of_nonneg_right _ (by unfold d; positivity)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [mul_sum]
    exact sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (p σ hσ))
      (highPlacementWeight_nonneg _ _ _ bp _)
  have sc := aux Ws η (fun σ hσ => hs σ (mem_filter.mp (mem_filter.mp hσ).1).1
    (mem_filter.mp (mem_filter.mp hσ).1).2 (mem_filter.mp hσ).2)
  rw [exp_add,show exp (-e) = Z from rfl,mul_comm Z (exp η),mul_assoc,mul_div_assoc (exp η)] at sc
  have Qs := sc.trans ((mul_le_mul_of_nonneg_left Bs (exp_pos _).le).trans_eq ηmult)
  have Q₁ := (aux W₁ _ (fun σ hσ => hg σ (mem_filter.mp hσ).1)).trans B₁
  have Q₂ := (aux W₂ _ (fun σ hσ => hg σ (mem_filter.mp (mem_filter.mp hσ).1).1)).trans B₂
  have es := sum_filter_add_sum_filter_not (Ω.filter keep) (fun σ => u σ ≤ K i) F
  have e₁ := sum_filter_add_sum_filter_not Ω keep F
  change (∑ σ ∈ Ws, F σ)+(∑ σ ∈ W₂, F σ) = _ at es
  change _+(∑ σ ∈ W₁, F σ) = _ at e₁
  rw [← es] at e₁
  change Z*(∑ σ ∈ Ω, F σ)/d ≤ _
  rw [← e₁,mul_add,mul_add,add_div,add_div]
  linarith only [Qs,Q₁,Q₂]

end Response.Zigzag.Replica.FibreRepair
