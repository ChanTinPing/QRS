module

public import ZigzagCellExposure
@[expose] public section

/-! Summing the actual row-column cell activity by size. The size-two
term uses the available row pairs and the actual column slots. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

private theorem cellCatalogue_sum (V : Finset X) (row : I → Finset X) (f : CellWitness I J X → ℝ) :
    (∑ c ∈ cellCatalogue V row, f c) =
      ∑ i : I, ∑ j : J, ∑ S ∈ ((row i ∩ V).powerset.filter (fun S => 2 ≤ S.card)), f (i,j,S) := by
  unfold cellCatalogue
  rw [sum_biUnion]
  · calc
      _ = ∑ p : I × J, ∑ S ∈ ((row p.1 ∩ V).powerset.filter (fun S => 2 ≤ S.card)), f (p.1,p.2,S) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_image]
        exact fun a _ b _ e => (congrArg Prod.snd (congrArg Prod.snd e))
      _ = _ := Fintype.sum_prod_type _
  · intro p _ q _ neq
    refine disjoint_left.mpr fun c h h' => ?_
    obtain ⟨S,_,e⟩ := mem_image.mp h
    obtain ⟨T,_,e'⟩ := mem_image.mp h'
    have eq := e.trans e'.symm
    exact neq (Prod.ext (congrArg (fun c : CellWitness I J X => c.1) eq)
      (congrArg (fun c : CellWitness I J X => c.2.1) eq))

theorem cellActivity_sum_size (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (w : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∑ c ∈ (cellCatalogue (J:=J) V row).filter (fun c => (cellVertices c).card = k),
      cellActivity V column (fun c => w (cellVertices c).card) c) =
      w k*((V.card:ℝ)⁻¹)^k*(∑ i, ((row i ∩ V).card.choose k:ℝ))*
        (∑ j, ((column j).card.descFactorial k:ℝ)) := by
  rw [sum_filter,cellCatalogue_sum]
  have e (i : I) (j : J) :
      (∑ S ∈ ((row i ∩ V).powerset.filter (fun S => 2 ≤ S.card)), if (cellVertices (i,j,S)).card = k then
        cellActivity V column (fun c => w (cellVertices c).card) (i,j,S) else 0) =
      ((row i ∩ V).card.choose k:ℝ)*(w k*((column j).card.descFactorial k:ℝ)*((V.card:ℝ)⁻¹)^k) := by
    rw [← sum_filter]
    have set_eq : (((row i ∩ V).powerset.filter (fun S => 2 ≤ S.card)).filter
        (fun S => (cellVertices (i,j,S)).card = k)) = (row i ∩ V).powersetCard k := by
      apply Finset.ext
      intro S
      rw [mem_filter,mem_filter,mem_powersetCard,mem_powerset,cellVertices]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hk⟩,h.2⟩⟩
    rw [set_eq]
    refine (sum_congr rfl (g:=fun _ => w k*((column j).card.descFactorial k:ℝ)*((V.card:ℝ)⁻¹)^k) (fun S hS => ?_)).trans ?_
    · unfold cellActivity cellSlotNumerator cellColumn cellVertices
      change w S.card*((column j).card.descFactorial S.card:ℝ)*((V.card:ℝ)⁻¹)^S.card = _
      rw [(mem_powersetCard.mp hS).2]
    · rw [sum_const,nsmul_eq_mul,card_powersetCard]
  simp_rw [e]
  let C (j : J) := ((column j).card.descFactorial k:ℝ)
  let R (i : I) := ((row i ∩ V).card.choose k:ℝ)
  let D := w k*((V.card:ℝ)⁻¹)^k
  change (∑ i, ∑ j, R i*(w k*C j*((V.card:ℝ)⁻¹)^k)) = D*(∑ i, R i)*(∑ j, C j)
  have a (i : I) (j : J) : R i*(w k*C j*((V.card:ℝ)⁻¹)^k) = D*R i*C j := by unfold D; ring
  simp_rw [a,← mul_sum,← sum_mul]
  rw [← mul_sum]

def pairRows (V : Finset X) (row : I → Finset X) : ℕ :=
  ∑ i, (row i ∩ V).card.choose 2

def pairColumns (column : J → Finset X) : ℕ := ∑ j, (column j).card.choose 2

theorem cellActivity_sum_two (V : Finset X) (row : I → Finset X) (column : J → Finset X) :
    (∑ c ∈ (cellCatalogue (J:=J) V row).filter (fun c => (cellVertices c).card = 2),
      cellActivity V column (fun c => (2:ℝ)^((cellVertices c).card.choose 2)-1) c) =
      2*(pairRows V row:ℝ)*(pairColumns column:ℝ)/(V.card:ℝ)^2 := by
  rw [cellActivity_sum_size V row column (fun k => (2:ℝ)^(k.choose 2)-1) (by norm_num)]
  have e (j : J) : ((column j).card.descFactorial 2:ℝ) = 2*((column j).card.choose 2:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    norm_num
  simp only [e,← mul_sum,pairRows,pairColumns,Nat.cast_sum,Nat.choose_two_right,inv_pow]
  norm_num
  ring

end Response.Zigzag.Replica.FibreRepair
