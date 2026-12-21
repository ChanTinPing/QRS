module

public import ZigzagActualTopCells
public import ZigzagFixedOverlapAverage
public import ZigzagCellActivityRates
@[expose] public section

/-! The actual small-occupancy placement estimate for one fixed
number of common top classes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def remainingCells (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) (σ : Equiv.Perm V) :
    Finset (CellWitness rows cols X) :=
  (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ).filter fun c => (cellVertices c).card < b

def residualCatalogue (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) :
    Finset (CellWitness rows cols X) :=
  (cellCatalogue (J:=cols) V (fun i : rows => i.val)).filter fun c => (cellVertices c).card < b

def residualActivity (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) : ℝ :=
  ∑ c ∈ residualCatalogue V rows cols b, cellActivity V (fun j : cols => j.val) overlapWeight c

set_option maxHeartbeats 900000 in
theorem actual_sparse_placement_small (V B H : Finset X) (rows cols : Finset (Finset X)) {b j K : ℕ}
    (hx : 0 < V.card) (bv : B ⊆ V) (hv : H ⊆ V) (hb : 2 ≤ b) (hK : 2*(b*j+K) ≤ V.card)
    (rowV : ∀ D ∈ rows, D ⊆ V) (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (rdis : (rows : Set (Finset X)).PairwiseDisjoint id)
    (cdis : (cols : Set (Finset X)).PairwiseDisjoint id)
    (same : (topBlocks rows b).card = (topBlocks cols b).card)
    (Ω : Finset (Equiv.Perm V))
    (co : ∀ σ ∈ Ω, (topMatches V (topBlocks rows b) (topBlocks cols b) σ).card = j)
    (occ : ∀ σ ∈ Ω, cellOccupancy (remainingCells V rows cols b σ) ≤ K)
    {t : ℝ} (tn : 0 ≤ t) (tl : t ≤ 1) :
    (∑ σ ∈ Ω, exp (t*slotOverlap V B H σ)*
      (2:ℝ)^(cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ)))/
        (V.card.factorial:ℝ) ≤
      topCoincidenceFactor V.card (topBlocks rows b).card b j *
        exp (residualActivity V rows cols b + t*(B.card:ℝ)*H.card/V.card +
          (2*(((b*j:ℕ):ℝ)+K)*K/V.card+3*t*(((b*j:ℕ):ℝ)+K)+t^2*V.card)) := by
  let Rt := topBlocks rows b
  let Ct := topBlocks cols b
  let F (σ : Equiv.Perm V) := if σ ∈ Ω then exp (t*slotOverlap V B H σ)*
    (2:ℝ)^(cellPairCount (remainingCells V rows cols b σ)) else 0
  let M := exp (residualActivity V rows cols b + t*(B.card:ℝ)*H.card/V.card +
    (2*(((b*j:ℕ):ℝ)+K)*K/V.card+3*t*(((b*j:ℕ):ℝ)+K)+t^2*V.card))
  have Fn (σ : Equiv.Perm V) : 0 ≤ F σ := by unfold F; split <;> positivity
  have rd : (Rt : Set (Finset X)).PairwiseDisjoint id :=
    fun D hD E hE neq => rdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 neq
  have cardA (A : Finset (Finset X)) (ha : A ∈ Rt.powersetCard j) : (A.biUnion id).card = b*j := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    rw [card_biUnion (fun D hD E hE neq => rd (sub hD) (sub hE) neq)]
    change (∑ D ∈ A, D.card) = _
    rw [
      sum_congr rfl (fun D hD => (mem_filter.mp (sub hD)).2),sum_const,Nat.nsmul_eq_mul,sz,Nat.mul_comm]
  have completion (A : Finset (Finset X)) (ha : A ∈ Rt.powersetCard j) (τ : Equiv.Perm V)
      (matched : ∀ D ∈ A, D.image (Slots.move τ) ∈ Ct) :
      (∑ σ ∈ univ.filter (fixedSlots V (A.biUnion id) τ), F σ) ≤ M*((V.card-b*j).factorial:ℝ) := by
    let S := A.biUnion id
    let Q := Ω.filter (fixedSlots V S τ)
    let row (i : rows) := i.val
    let column (i : cols) := i.val
    let keep (c : CellWitness rows cols X) := (cellVertices c).card < b
    have ekeep (σ : Equiv.Perm V) (d : DecidablePred keep) :
        @Finset.filter _ keep d (activeCells V row column σ) = remainingCells V rows cols b σ := by
      ext c
      simp only [mem_filter,keep,row,column,remainingCells]
    have Asub := (mem_powersetCard.mp ha).1
    have sv : S ⊆ V := by
      refine biUnion_subset.mpr (fun D hD => ?_)
      exact rowV _ (mem_filter.mp (Asub hD)).1
    have cS : S.card = b*j := cardA A ha
    have separate (σ) (hσ : σ ∈ Q) (c : CellWitness rows cols X) (hc : c ∈ remainingCells V rows cols b σ) :
        Disjoint S (cellVertices c) := by
      have τσ := (mem_filter.mp hσ).2
      have subA : A ⊆ topMatches V Rt Ct σ := by
        intro D hd
        refine mem_filter.mpr ⟨Asub hd,?_⟩
        rw [image_congr (s:=D) (fun v hv => τσ v (mem_biUnion.mpr ⟨D,hd,hv⟩))]
        exact matched D hd
      exact topResidualCells_disjoint rows cols hb rowV rdis cdis σ subA (mem_filter.mp hc).1 (mem_filter.mp hc).2
    have oo (σ) (hσ : σ ∈ Q) : cellOccupancy (remainingCells V rows cols b σ) ≤ K := occ σ (mem_filter.mp hσ).1
    have sub (σ : Equiv.Perm V) (_ : σ ∈ Q) : remainingCells V rows cols b σ ⊆ residualCatalogue V rows cols b := by
      intro c hc
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
    have wn (c : CellWitness rows cols X) : 0 ≤ overlapWeight c := by
      unfold overlapWeight
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have eq (σ : Equiv.Perm V) : (∏ c ∈ remainingCells V rows cols b σ, (1+overlapWeight c)) =
        (2:ℝ)^(cellPairCount (remainingCells V rows cols b σ)) := by
      unfold overlapWeight cellPairCount
      simp only [add_comm (1:ℝ),sub_add_cancel,prod_pow_eq_pow_sum]
    have m := fixedCellAverage_overlap_small V S B H τ row column hx sv bv hv
      (fun i k ne => rdis i.property k.property (fun eq => ne (Subtype.ext eq)))
      (fun i k ne => cdis i.property k.property (fun eq => ne (Subtype.ext eq)))
      keep overlapWeight wn Q (residualCatalogue V rows cols b) (by intro σ hs; rw [ekeep]; exact sub σ hs)
      (fun σ hσ => (mem_filter.mp hσ).2) (by intro σ hs; rw [ekeep]; exact separate σ hs) (by rwa [cS])
      (by intro σ hs; rw [ekeep]; exact oo σ hs) tn tl
    unfold fixedCellAverage at m
    simp_rw [ekeep] at m
    change (∑ σ ∈ Q, exp (t*slotOverlap V B H σ)*
      ∏ c ∈ remainingCells V rows cols b σ, (1+overlapWeight c))/((V.card-S.card).factorial:ℝ) ≤ _ at m
    simp_rw [eq] at m
    rw [cS] at m
    change _ ≤ M at m
    unfold F
    rw [← sum_filter,filter_filter]
    have eqQ : ((univ : Finset (Equiv.Perm V)).filter
      (fun σ => fixedSlots V S τ σ ∧ σ ∈ Ω)) = Q := by ext σ; simp [Q,and_comm]
    rw [eqQ]
    exact (div_le_iff₀ (by positivity)).mp m
  have p := topMatches_exact_weighted_le V Rt Ct b j same (by omega)
    (fun D hD => (mem_filter.mp hD).2) (fun D hD => (mem_filter.mp hD).2) rd F Fn (exp_pos _).le completion
  have sumF : (∑ σ ∈ univ.filter (fun σ => (topMatches V Rt Ct σ).card = j), F σ) =
      ∑ σ ∈ Ω, exp (t*slotOverlap V B H σ)*(2:ℝ)^(cellPairCount (remainingCells V rows cols b σ)) := by
    unfold F
    rw [← sum_filter,filter_filter]
    have e : ((univ : Finset (Equiv.Perm V)).filter (fun σ =>
        (topMatches V Rt Ct σ).card = j ∧ σ ∈ Ω)) = Ω := by
      ext σ
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun hs => ⟨co σ hs,hs⟩⟩
    rw [e]
  rw [sumF] at p
  rw [mul_comm (topCoincidenceFactor _ _ _ _)]
  refine le_trans (le_of_eq ?_) p
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  rw [cellPairCount_top_split rows cols hb rowV rCap cCap σ,co σ hσ,pow_add]
  simp only [remainingCells]
  ring

end Response.Zigzag.Replica.FibreRepair
