module

public import ZigzagLowSparsePlacement
public import ZigzagChargedResidualWindow
@[expose] public section

/-! The product-law sparse occupancy tail, with the top cells
included in the activity sum. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

set_option maxHeartbeats 1100000 in
theorem lowPlacement_large_le (V : Finset X) (rows cols : Finset (Finset X)) {b K L : ℕ}
    (hb : 4 ≤ b) (hv : b < V.card) (hL : 4*b*L ≤ V.card)
    (rv : ∀ D ∈ rows, D ⊆ V) (cv : ∀ D ∈ cols, D ⊆ V)
    (rc : ∀ D ∈ rows, D.card ≤ b) (cc : ∀ D ∈ cols, D.card ≤ b)
    (rd : (rows : Set (Finset X)).PairwiseDisjoint id) (cd : (cols : Set (Finset X)).PairwiseDisjoint id)
    {β : ℝ} (βn : 0 ≤ β) (Ω : Finset (Equiv.Perm V))
    (occ : ∀ σ ∈ Ω, K ≤ cellOccupancy (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ))
    (near : ∀ σ ∈ Ω, cellOccupancy ((activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ).filter
      (fun c => 4*b < 5*(cellVertices c).card)) ≤ L) :
    (∑ σ ∈ Ω, lowPlacementWeight V rows cols b β σ)/(V.card.factorial:ℝ) ≤
      exp (-(K:ℝ)/b+
        residualChargedActivity V rows cols b V.card L (1/(b:ℝ)) (fun c => 4*b < 5*(cellVertices c).card)+
        exp (2*β+2)*scaledPlacementTerm V.card b b) := by
  let row (i : rows) := i.val
  let column (i : cols) := i.val
  let sz (c : CellWitness rows cols X) := (cellVertices c).card
  let big (c : CellWitness rows cols X) := 4*b < 5*sz c
  let a := 1/(b:ℝ)
  let w (c : CellWitness rows cols X) := (if sz c = b then exp (2*β) else 1)*(2:ℝ)^((sz c).choose 2)-1
  let Cat := cellCatalogue (J:=cols) V row
  let C := Cat.filter (fun c => sz c ≤ b)
  have wb (c : CellWitness rows cols X) : 0 ≤ w c := by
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
  have p (σ : Equiv.Perm V) : (∏ c ∈ activeCells V row column σ, (1+w c)) =
      lowPlacementWeight V rows cols b β σ := by
    have z (c : CellWitness rows cols X) :
        1+w c = (if sz c = b then exp (2*β) else 1)*(2:ℝ)^((sz c).choose 2) := by unfold w; ring
    unfold lowPlacementWeight
    simp_rw [z,prod_mul_distrib,prod_pow_eq_pow_sum]
    rw [← prod_filter]
    have e : (activeCells V row column σ).filter (fun c => sz c = b) = topRowCells V rows cols b σ := by
      ext c
      simp only [topRowCells,row,column,sz,mem_filter]
    rw [e,prod_const,topRowCells_card rows cols (by omega) rv rc cc σ,← exp_natCast_mul]
    unfold cellPairCount row column sz
    rw [mul_comm (2*β)]
  have hL' : 1000*L ≤ 255*(V.card-(∅ : Finset X).card) := by
    have e := (Nat.mul_le_mul_right L (show 4 ≤ 4*b by omega)).trans hL
    simp only [card_empty,Nat.sub_zero]
    omega
  have eg (σ : Equiv.Perm V) (dec : DecidablePred big) :
      @Finset.filter _ big dec (activeCells V row column σ) =
        (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ).filter
          (fun c => 4*b < 5*(cellVertices c).card) := by
    ext c
    simp only [mem_filter,big,sz,row,column]
  have tail := fixedCellAverage_tail V ∅ (Equiv.refl V) row column
    (empty_subset _) (by rw [card_empty]; omega)
    (fun i j ne => rd i.property j.property (fun e => ne (Subtype.ext e)))
    (fun i j ne => cd i.property j.property (fun e => ne (Subtype.ext e)))
    (fun _ => True) big w wb Ω C
    (by simpa only [filter_true] using support)
    (by intro σ hσ u hu; simp at hu)
    (by simp)
    hL' (by
      intro σ hσ
      rw [filter_true,eg]
      convert near σ hσ using 2
      ext c
      simp only [mem_filter])
    (by simpa only [filter_true] using occ)
    (show 0 ≤ a by unfold a; positivity)
  simp only [fixedCellAverage,filter_true,one_mul,card_empty,Nat.sub_zero,p] at tail
  let c (t : CellWitness rows cols X) :=
    occupancyChargedWeight w a t*cellSlotNumerator column t*fixedCellPayment V.card L big t
  have act : ∑ t ∈ C, c t ≤ residualChargedActivity V rows cols b V.card L a big+
      exp (2*β+2)*scaledPlacementTerm V.card b b := by
    let C₁ := residualCatalogue V rows cols b
    let C₂ := Cat.filter (fun t => sz t = b)
    have Cu : C = C₁ ∪ C₂ := by
      ext t
      simp only [C,Cat,C₁,C₂,residualCatalogue,row,sz,mem_filter,mem_union]
      constructor
      · rintro ⟨h,k⟩
        exact (lt_or_eq_of_le k).imp (fun k => ⟨h,k⟩) (fun k => ⟨h,k⟩)
      · rintro (⟨h,k⟩|⟨h,k⟩) <;> exact ⟨h,k.le⟩
    have dis : Disjoint C₁ C₂ := by
      refine disjoint_left.mpr (fun t h₁ h₂ => ?_)
      have a : sz t < b := (mem_filter.mp h₁).2
      have e : sz t = b := (mem_filter.mp h₂).2
      omega
    rw [Cu,sum_union dis]
    apply add_le_add
    · unfold residualChargedActivity
      apply le_of_eq
      apply sum_congr rfl
      intro t ht
      have neq : sz t ≠ b := (mem_filter.mp ht).2.ne
      unfold c w occupancyChargedWeight overlapWeight
      simp only [ite_eq_right neq,one_mul,sz,column]
    · let U (n : ℕ) := exp (2*β+2)*(2:ℝ)^(n.choose 2)
      have upper (t : CellWitness rows cols X) (ht : t ∈ C₂) : c t ≤
          cellActivity V column (fun t => U (sz t)) t := by
        have e := (mem_filter.mp ht).2
        have bigT : big t := by unfold big; rw [e]; omega
        have xp : 0 < (V.card:ℝ) := by exact_mod_cast (show 0 < V.card by omega)
        have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
        have r : (L:ℝ)/V.card*(b:ℝ) ≤ 1/4 := by
          have e : (4:ℝ)*b*L ≤ V.card := by exact_mod_cast hL
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ xp).mpr (by linarith)
        have expb : exp (a*sz t)*(exp ((L:ℝ)/V.card))^(sz t) ≤ exp 2 := by
          rw [← exp_natCast_mul,← exp_add,e]
          unfold a
          rw [div_mul_cancel₀ _ bp.ne',mul_comm (b:ℝ)]
          exact exp_le_exp.mpr (by linarith)
        have v (s : CellWitness rows cols X) : 0 ≤ cellSlotNumerator column s := by unfold cellSlotNumerator; positivity
        unfold c occupancyChargedWeight fixedCellPayment
        rw [ite_eq_left bigT,mul_pow]
        have we : 1+w t = exp (2*β)*(2:ℝ)^((sz t).choose 2) := by unfold w; rw [ite_eq_left e]; ring
        rw [we]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (v t)) (by positivity)).trans ?_
        unfold cellActivity U
        rw [exp_add]
        calc
          _ = (exp (a*sz t)*(exp ((L:ℝ)/V.card))^(sz t))*
            (exp (2*β)*(2:ℝ)^((sz t).choose 2)*cellSlotNumerator column t*((V.card:ℝ)⁻¹)^(sz t)) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right expb (by positivity [v t])).trans_eq (by unfold sz; ring)
      refine (sum_le_sum upper).trans ?_
      have rp (i : rows) : (row i ∩ V).card ≤ b := (card_le_card inter_subset_left).trans (rc _ i.property)
      have rT : ∑ i : rows, (row i ∩ V).card ≤ V.card := by
        have e (i : rows) : row i ∩ V = row i := inter_eq_left.mpr (rv _ i.property)
        simpa only [e,row] using placement_capacities_total V rows rv rd
      have h := cellActivity_le_placementTerm V row column (by omega : 0 < b) hv (by omega : 2 ≤ b) rp
        (fun j => cc _ j.property) rT (placement_capacities_total V cols cv cd)
        U (exp_pos _).le (by unfold U; exact le_rfl)
      simpa only [C₂,Cat,sz,scaledPlacementTerm,mul_assoc] using h
  refine tail.trans (exp_le_exp.mpr ?_)
  change -a*K+(∑ t ∈ C, c t) ≤ _
  have eq : -a*(K:ℝ) = -(K:ℝ)/b := by unfold a; ring
  rw [eq,add_assoc]
  exact add_le_add_right act _

end Response.Zigzag.Replica.FibreRepair
