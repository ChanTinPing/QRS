module

public import ZigzagTopCellActivity
@[expose] public section

/-! The product-law placement estimate on one residue in the
small-occupancy range of VII (3). -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def lowPlacementWeight (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) (β : ℝ)
    (σ : Equiv.Perm V) : ℝ :=
  exp (2*β*(topMatches V (topBlocks rows b) (topBlocks cols b) σ).card)*
    (2:ℝ)^(cellPairCount (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ))

set_option maxHeartbeats 1000000 in
theorem lowPlacement_small_le_general (V : Finset X) (rows cols : Finset (Finset X)) {b K : ℕ}
    (hb : 3 ≤ b) (hv : b < V.card) (hK : 2*K ≤ V.card)
    (rv : ∀ D ∈ rows, D ⊆ V) (cv : ∀ D ∈ cols, D ⊆ V)
    (rc : ∀ D ∈ rows, D.card ≤ b) (cc : ∀ D ∈ cols, D.card ≤ b)
    (rd : (rows : Set (Finset X)).PairwiseDisjoint id) (cd : (cols : Set (Finset X)).PairwiseDisjoint id)
    {β : ℝ} (βn : 0 ≤ β) (Ω : Finset (Equiv.Perm V))
    (occ : ∀ σ ∈ Ω, cellOccupancy (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ) ≤ K) :
    (∑ σ ∈ Ω, lowPlacementWeight V rows cols b β σ)/(V.card.factorial:ℝ) ≤
      exp ((K:ℝ)^2/V.card+
        2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2 +
        (∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j) +
        exp (2*β)*(((topBlocks rows b).card:ℝ)*(topBlocks cols b).card/expected V.card b)) := by
  let row (i : rows) := i.val
  let column (i : cols) := i.val
  let sz (c : CellWitness rows cols X) := (cellVertices c).card
  let w (j : ℕ) := (if j = b then exp (2*β) else 1)*(2:ℝ)^(j.choose 2)-1
  let Cat := cellCatalogue (J:=cols) V row
  let C := Cat.filter (fun c => sz c ≤ b)
  have wn (c : CellWitness rows cols X) : 0 ≤ w (sz c) := by
    unfold w
    rw [sub_nonneg]
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by norm_num))
    split
    · exact one_le_exp_iff.mpr (by positivity)
    · rfl
  have support (σ : Equiv.Perm V) (_ : σ ∈ Ω) : activeCells V row column σ ⊆ C := by
    intro c hc
    have cm := (mem_filter.mp hc).1
    have s := (cellCatalogue_mem V row c).mp cm
    exact mem_filter.mpr ⟨cm,(card_le_card (s.1.trans inter_subset_left)).trans (rc _ (cellRow c).property)⟩
  have p (σ : Equiv.Perm V) : cellWeight V row column (fun c => w (sz c)) σ =
      lowPlacementWeight V rows cols b β σ := by
    have z (c : CellWitness rows cols X) :
        1+w (sz c) = (if sz c = b then exp (2*β) else 1)*(2:ℝ)^((sz c).choose 2) := by unfold w; ring
    unfold cellWeight lowPlacementWeight
    simp_rw [z,prod_mul_distrib,prod_pow_eq_pow_sum]
    rw [← prod_filter]
    have e : (activeCells V row column σ).filter (fun c => sz c = b) = topRowCells V rows cols b σ := by
      ext c
      simp only [topRowCells,row,column,sz,mem_filter]
    rw [e,prod_const,topRowCells_card rows cols (by omega) rv rc cc σ,← exp_natCast_mul]
    unfold cellPairCount row column sz
    rw [mul_comm (2*β)]
  let c (t : CellWitness rows cols X) := cellActivity V column (fun c => w (sz c)) t
  have activity : ∑ t ∈ C, c t ≤
      2*(pairRows V row:ℝ)*(pairColumns column:ℝ)/(V.card:ℝ)^2+
      (∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j)+
      exp (2*β)*(((topBlocks rows b).card:ℝ)*(topBlocks cols b).card/expected V.card b) := by
    let C₁ := residualCatalogue V rows cols b
    let C₂ := Cat.filter (fun t => sz t = b)
    have Cu : C = C₁ ∪ C₂ := by
      ext t
      simp only [C,Cat,C₁,C₂,residualCatalogue,row,sz,mem_filter,mem_union]
      constructor
      · rintro ⟨ht,hc⟩
        exact (lt_or_eq_of_le hc).imp (fun h => ⟨ht,h⟩) (fun h => ⟨ht,h⟩)
      · rintro (⟨ht,hc⟩|⟨ht,hc⟩)
        · exact ⟨ht,hc.le⟩
        · exact ⟨ht,hc.le⟩
    have dis : Disjoint C₁ C₂ := by
      refine disjoint_left.mpr (fun t h₁ h₂ => ?_)
      have a : sz t < b := (mem_filter.mp h₁).2
      have e : sz t = b := (mem_filter.mp h₂).2
      omega
    rw [Cu,sum_union dis]
    refine add_le_add ?_ ?_
    · have cEq (t : CellWitness rows cols X) (ht : t ∈ C₁) :
          c t = cellActivity V column overlapWeight t := by
        have e : sz t ≠ b := (mem_filter.mp ht).2.ne
        unfold c cellActivity overlapWeight w
        simp only [ite_eq_right e,one_mul,sz]
      rw [sum_congr rfl cEq]
      exact residualActivity_le V rows cols hb hv rv cv rc cc rd cd
    · have cEq (t : CellWitness rows cols X) (ht : t ∈ C₂) : c t =
          cellActivity V column (fun t => exp (2*β)*(2:ℝ)^((cellVertices t).card.choose 2)-1) t := by
        have e : sz t = b := (mem_filter.mp ht).2
        unfold c cellActivity w
        simp only [ite_eq_left e,sz]
      rw [sum_congr rfl cEq]
      exact topActivity_product_le_general rows cols (by omega) hv.le rv rc cc
  have h := cellAverage_small_occupancy V row column (by omega)
    (fun i j ne => rd i.property j.property (fun e => ne (Subtype.ext e)))
    (fun i j ne => cd i.property j.property (fun e => ne (Subtype.ext e)))
    (fun c => w (sz c)) wn Ω C support hK occ
  unfold cellAverage at h
  simp_rw [p] at h
  refine h.trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [activity])

theorem lowPlacement_small_le (V : Finset X) (rows cols : Finset (Finset X)) {b K : ℕ}
    (hb : 3 ≤ b) (hv : b < V.card) (hK : 2*K ≤ V.card)
    (rv : ∀ D ∈ rows, D ⊆ V) (cv : ∀ D ∈ cols, D ⊆ V)
    (rc : ∀ D ∈ rows, D.card ≤ b) (cc : ∀ D ∈ cols, D.card ≤ b)
    (rd : (rows : Set (Finset X)).PairwiseDisjoint id) (cd : (cols : Set (Finset X)).PairwiseDisjoint id)
    (same : (topBlocks rows b).card = (topBlocks cols b).card)
    {β : ℝ} (βn : 0 ≤ β) (Ω : Finset (Equiv.Perm V))
    (occ : ∀ σ ∈ Ω, cellOccupancy (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ) ≤ K) :
    (∑ σ ∈ Ω, lowPlacementWeight V rows cols b β σ)/(V.card.factorial:ℝ) ≤
      exp ((K:ℝ)^2/V.card+
        2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2 +
        (∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j) +
        exp (2*β)*topPoissonMean V.card (topBlocks rows b).card b) := by
  have o := lowPlacement_small_le_general V rows cols hb hv hK rv cv rc cc rd cd βn Ω occ
  rw [← same] at o
  rw [topPoissonMean_expected]
  simpa only [pow_two] using o

theorem lowPlacement_small_window {x k b K : ℕ → ℕ} {a ζ ε : ℝ}
    (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hK : OrderAt x (fun i => (K i:ℝ)) ζ) (ha : 3/2 < a) (zh : ζ < 1/2) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (X : Type) [DecidableEq X], ∀ (V : Finset X) (rows cols : Finset (Finset X)),
      V.card = x i → (∀ D ∈ rows, D ⊆ V) → (∀ D ∈ cols, D ⊆ V) →
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset X)).PairwiseDisjoint id → (cols : Set (Finset X)).PairwiseDisjoint id →
      (topBlocks rows (b i)).card = k i → (topBlocks cols (b i)).card = k i →
      ∀ (Ω : Finset (Equiv.Perm V)),
      (∀ σ ∈ Ω, cellOccupancy (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ) ≤ K i) →
      exp (-(2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2)-
          topPoissonMean (x i) (k i) (b i))*
        (∑ σ ∈ Ω, lowPlacementWeight V rows cols (b i) (topTilt (x i) (k i) (b i)) σ)/(V.card.factorial:ℝ) ≤ 1+ε := by
  let β i := topTilt (x i) (k i) (b i)
  let S i := topPoissonMean (x i) (k i) (b i)
  let E := OrderAt.base h.large
  have hS : OrderAt x S (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by simpa only [β,topTilt,S,show 2-a-1 = 1-a by ring] using hS.div hk
  have q : 0 < log (1+ε) := log_pos (by linarith)
  let η := log (1+ε)/3
  have ηp : 0 < η := by unfold η; positivity
  have βsmall := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hβ).smaller
    (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  have h₁ := ((hK.nat 2).div E).zero h.large (by norm_num; linarith)
  have h₂ := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (hβ.mul hS)).zero h.large (by linarith)
  have room := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hK).smaller E h.large (by linarith)
  filter_upwards [peak_geometry h,hβ.pos,hS.pos,βsmall,h₁.eventually (gt_mem_nhds ηp),h₂.eventually (gt_mem_nhds ηp),
    scaledPlacementTerm_intermediate_window h (by linarith) ηp,room] with
    i g βp Sp βs e₁ e₂ e₃ room X _ V rows cols eq rv cv rc cc rd cd rk ck Ω occ
  let B := 2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2
  have Kroom : 2*K i ≤ V.card := by rw [eq]; exact_mod_cast room.le
  have e := lowPlacement_small_le V rows cols (by omega : 3 ≤ b i) (by rw [eq]; exact g.2.2.1) Kroom
    rv cv rc cc rd cd (rk.trans ck.symm) βp.le Ω occ
  have e' : (∑ σ ∈ Ω, lowPlacementWeight V rows cols (b i) (β i) σ)/(V.card.factorial:ℝ) ≤
      exp ((K i:ℝ)^2/(x i:ℝ)+B+(∑ j ∈ Ico 3 (b i), scaledPlacementTerm (x i) (b i) j)+exp (2*β i)*S i) := by
    refine e.trans_eq ?_
    change exp (_ + B + _ + _) = _
    rw [eq,rk]
  have exp₂ := Real.abs_exp_sub_one_le (show |2*β i| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact βs.le)
  rw [abs_of_nonneg (show 0 ≤ 2*β i by positivity)] at exp₂
  have e₄ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans exp₂) Sp.le
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left e' (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_log (show 0 < 1+ε by positivity)]
  apply exp_le_exp.mpr
  change -B-S i+((K i:ℝ)^2/x i+B+_+exp (2*β i)*S i) ≤ log (1+ε)
  change 4*(β i*S i) < η at e₂
  unfold η at e₁ e₂ e₃
  nlinarith only [e₁,e₂,e₃,e₄]

end Response.Zigzag.Replica.FibreRepair
