module

public import CriticalQueryTrueResidualForestActualHoleAdaptive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestAdjacencyDiscrepancy (H : Finset V) (A : V→V→ℝ) (p : ℝ) : ℝ :=
  (∑ x∈H,∑ y∈H,A x y)-p*(H.card:ℝ)^2

/-- Signed density cancellation when deleting an arbitrary block. The
large expected edge change cancels against the changed square of host
size, leaving only centered rows and the block's own discrepancy. -/
theorem forest_density_delete_identity (H K : Finset V) (hKH : K⊆H)
    (A : V→V→ℝ) (hSym : ∀ x y,A x y=A y x) (p : ℝ) :
    let J := H\K
    forestAdjacencyDiscrepancy H A p-forestAdjacencyDiscrepancy K A p =
      2*(∑ x∈J,((∑ y∈H,A x y)-p*(H.card:ℝ)))-forestAdjacencyDiscrepancy J A p := by
  classical
  let J := H\K
  have hJ : J⊆H := sdiff_subset
  have hPart : J∪K=H := sdiff_union_of_subset hKH
  have hDis : Disjoint J K := disjoint_left.mpr (fun x hx hk=>(mem_sdiff.mp hx).2 hk)
  have hSum (f : V→ℝ) : ∑ x∈H,f x=(∑ x∈J,f x)+(∑ x∈K,f x) := by
    conv_lhs => rw [←hPart]
    rw [sum_union hDis]
  have hCard : (H.card:ℝ)=(J.card:ℝ)+(K.card:ℝ) := by
    exact_mod_cast (by rw [←hPart,card_union_of_disjoint hDis] : H.card=J.card+K.card)
  have hRow (x : V) : (∑ y∈H,A x y)=(∑ y∈J,A x y)+(∑ y∈K,A x y) := hSum _
  have hCross : (∑ x∈J,∑ y∈K,A x y)=∑ x∈K,∑ y∈J,A x y := by
    rw [sum_comm]
    exact sum_congr rfl (fun x _=>sum_congr rfl (fun y _=>hSym y x))
  unfold forestAdjacencyDiscrepancy
  change (∑ x∈H,∑ y∈H,A x y)-p*(H.card:ℝ)^2-
        ((∑ x∈K,∑ y∈K,A x y)-p*(K.card:ℝ)^2)=
      2*(∑ x∈J,((∑ y∈H,A x y)-p*(H.card:ℝ)))-
        ((∑ x∈J,∑ y∈J,A x y)-p*(J.card:ℝ)^2)
  rw [hSum (fun x=>∑ y∈H,A x y)]
  simp only [hRow,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [hCross,hCard]
  ring

theorem forest_density_delete_bound (H K : Finset V) (hKH : K⊆H)
    (A : V→V→ℝ) (hSym : ∀ x y,A x y=A y x) (p E Z : ℝ)
    (hRows : ∀ x∈H\K, |(∑ y∈H,A x y)-p*(H.card:ℝ)|≤E)
    (hBlock : |forestAdjacencyDiscrepancy (H\K) A p|≤Z) :
    |forestAdjacencyDiscrepancy H A p-forestAdjacencyDiscrepancy K A p|≤
      2*((H\K).card:ℝ)*E+Z := by
  rw [forest_density_delete_identity H K hKH A hSym p]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  have hSum := (abs_sum_le_sum_abs (fun x=>(∑ y∈H,A x y)-p*(H.card:ℝ)) (H\K)).trans
    (sum_le_sum hRows)
  rw [sum_const,nsmul_eq_mul] at hSum
  simpa only [mul_assoc] using add_le_add (mul_le_mul_of_nonneg_left hSum (by norm_num)) hBlock

/-- In a triangle-free host the loss from exposing one selected label
lies in its closed star, whose internal ordered edge count is at most
twice its size. The row-based signed density bound therefore does not
pay the full squared degree of the deleted block. -/
theorem forest_closed_star_discrepancy (G : SimpleGraph V) (J : Finset V)
    (z : V) (p : ℝ) (hp : 0≤p)
    (hJ : ∀ x∈J,x=z∨G.Adj z x)
    (hStar : ∀ x y,G.Adj z x → G.Adj z y → ¬G.Adj x y) :
    |forestAdjacencyDiscrepancy J (forestAdjMatrix G) p|≤
      2*(J.card:ℝ)+p*(J.card:ℝ)^2 := by
  classical
  unfold forestAdjacencyDiscrepancy
  have hnon : 0≤∑ x∈J,∑ y∈J,forestAdjMatrix G x y :=
    sum_nonneg (fun x _=>sum_nonneg (fun y _=>by unfold forestAdjMatrix; split <;> norm_num))
  have hSum : (∑ x∈J,∑ y∈J,forestAdjMatrix G x y) ≤2*(J.card:ℝ) := by
    calc
      _ ≤ ∑ x∈J,∑ y∈J,((if x=z then (1:ℝ) else 0)+(if y=z then 1 else 0)) := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        by_cases hX : x=z <;> by_cases hY : y=z
        · unfold forestAdjMatrix
          simp only [hX,hY,if_true]
          split <;> norm_num
        · simp only [hX,hY,if_true,if_false,add_zero]
          unfold forestAdjMatrix
          split <;> norm_num
        · simp only [hX,hY,if_true,if_false,zero_add]
          unfold forestAdjMatrix
          split <;> norm_num
        · have hFalse := hStar x y ((hJ x hx).resolve_left hX) ((hJ y hy).resolve_left hY)
          simp [forestAdjMatrix,hX,hY,hFalse]
      _ ≤ _ := by
        have h1 : (∑ x∈J,if x=z then (1:ℝ) else 0)≤1 := by
          rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
          exact_mod_cast (card_le_card (show J.filter (fun x=>x=z)⊆{z} from
            fun x hx=>mem_singleton.mpr (mem_filter.mp hx).2)).trans_eq (card_singleton _)
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]
        linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J.card)]
  exact (abs_sub _ _).trans (add_le_add (by simpa only [abs_of_nonneg hnon] using hSum)
    (by rw [abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]))

theorem forest_actual_hole_signed_insert
    (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (z : V)
    (p E : ℝ) (hp : 0≤p) (hE : 0≤E) (D : ℕ)
    (hDeg : (R.filter (G.Adj z)).card≤D)
    (hStar : ∀ x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (hRows : let H := residualClosedHole G R S
      ∀ x∈H,|(∑ y∈H,forestAdjMatrix G x y)-p*(H.card:ℝ)|≤E) :
    let H := residualClosedHole G R S
    let K := residualClosedHole G R (insert z S)
    let c := (D:ℝ)+1
    |forestAdjacencyDiscrepancy H (forestAdjMatrix G) p-
       forestAdjacencyDiscrepancy K (forestAdjMatrix G) p|≤2*c*E+2*c+p*c^2 := by
  classical
  let H := residualClosedHole G R S
  let K := residualClosedHole G R (insert z S)
  let J := H\K
  have hKH : K⊆H := by
    intro x hx
    obtain ⟨hxR,hN,hNo⟩ := (mem_residualClosedHole_iff G R (insert z S) x).mp hx
    exact (mem_residualClosedHole_iff G R S x).mpr
      ⟨hxR,fun h=>hN (mem_insert_of_mem h),fun y hy=>hNo y (mem_insert_of_mem hy)⟩
  have hJ (x : V) (hx : x∈J) : x=z∨G.Adj z x := by
    obtain ⟨hxH,hxK⟩ := mem_sdiff.mp hx
    obtain ⟨hxR,hN,hNo⟩ := (mem_residualClosedHole_iff G R S x).mp hxH
    by_cases he : x=z
    · exact Or.inl he
    · refine Or.inr ?_
      by_contra h
      apply hxK
      refine (mem_residualClosedHole_iff G R (insert z S) x).mpr
        ⟨hxR,fun hh=>(mem_insert.mp hh).elim he hN,?_⟩
      intro y hy hxy
      rcases mem_insert.mp hy with rfl|hy
      · exact h hxy.symm
      · exact hNo y hy hxy
  have hJSub : J⊆insert z (R.filter (G.Adj z)) := by
    intro x hx
    rcases hJ x hx with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨((mem_residualClosedHole_iff G R S x).mp (mem_sdiff.mp hx).1).1,h⟩)
  have hJcard : J.card≤D+1 := (card_le_card hJSub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hDeg 1))
  have hlen : (J.card:ℝ)≤(D:ℝ)+1 := by exact_mod_cast hJcard
  have hB := forest_closed_star_discrepancy G J z p hp hJ hStar
  have hBound := forest_density_delete_bound H K hKH (forestAdjMatrix G)
    (forest_adj_matrix_symm G) p E _ (fun x hx=>hRows x (mem_sdiff.mp hx).1) hB
  refine hBound.trans ?_
  change 2*(J.card:ℝ)*E+(2*(J.card:ℝ)+p*(J.card:ℝ)^2)≤_
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ)≤2)) hE
  have h₂ := mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ)≤2)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((show (0:ℝ)≤(J.card:ℝ) from Nat.cast_nonneg _)) hlen 2) hp
  linarith only [h₁,h₂,h₃]

end
end JSP960.CriticalQuery.FixedSample

