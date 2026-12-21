module

public import ZigzagChargedResidualWindow
public import ZigzagHighSparsePlacementWindow
public import ZigzagHighMarkCoarse
public import ZigzagTopTail
@[expose] public section

/-! The actual placement tail at a fixed top coincidence count,
with the separately integrated mark ratio. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem highPlacementWeight_tail_le {x k b j K L : ℕ} (hb : 2 ≤ b)
    (left : b*j < x) (hL : 1000*L ≤ 255*(x-b*j)) (rows cols : Finset (Finset (Fin x)))
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (rdis : (rows : Set (Finset (Fin x))).PairwiseDisjoint id)
    (cdis : (cols : Set (Finset (Fin x))).PairwiseDisjoint id)
    (rk : (topBlocks rows b).card = k) (ck : (topBlocks cols b).card = k)
    (Ω : Finset (Equiv.Perm (univ : Finset (Fin x))))
    (co : ∀ σ ∈ Ω, (topMatches univ (topBlocks rows b) (topBlocks cols b) σ).card = j)
    (large : ∀ σ ∈ Ω, cellOccupancy ((remainingCells univ rows cols b σ).filter
      (fun c => 4*b < 5*(cellVertices c).card)) ≤ L)
    (occ : ∀ σ ∈ Ω, K ≤ cellOccupancy (remainingCells univ rows cols b σ))
    {m B : ℝ}
    (mark : ∀ σ ∈ Ω, highPairMarkRatio (topBlocks rows b ∪ Slots.rename σ.symm (topBlocks cols b)) k b ≤ exp m)
    (activity : residualChargedActivity (univ : Finset (Fin x)) rows cols b (x-b*j) L (1/(b:ℝ))
      (fun c => 4*b < 5*(cellVertices c).card) ≤ B) :
    exp (-placementEdgeExponent univ rows cols) * (∑ σ ∈ Ω, highPlacementWeight univ rows cols k b σ)/
        (x.factorial:ℝ) ≤ topCoincidenceFactor x k b j*exp (m-(K:ℝ)/b+B) := by
  let V : Finset (Fin x) := univ
  let g (σ : Equiv.Perm V) := cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ)
  have xV : V.card = x := by simp [V]
  have m₁ : (∑ σ ∈ Ω, highPlacementWeight V rows cols k b σ) ≤ exp m*(∑ σ ∈ Ω, (2:ℝ)^(g σ)) := by
    rw [mul_sum]
    exact sum_le_sum (fun σ hs => (mul_le_mul_of_nonneg_left (mark σ hs) (by positivity : 0 ≤ (2:ℝ)^(g σ))).trans_eq (mul_comm _ _))
  have m₂ : exp (-placementEdgeExponent V rows cols) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact neg_nonpos.mpr (by unfold placementEdgeExponent; positivity)
  have m₃ := actual_sparse_placement_tail V rows cols hb (by rwa [xV]) (by rwa [xV]) (fun D _ => subset_univ D)
    rCap cCap rdis cdis (rk.trans ck.symm) Ω co (fun c => 4*b < 5*(cellVertices c).card)
    (by
      intro σ hs
      convert large σ hs using 2
      ext c
      simp only [mem_filter,V]) occ
    (show 0 ≤ 1/(b:ℝ) by positivity)
  rw [xV,rk] at m₃
  have n₁ : 0 ≤ exp m*(∑ σ ∈ Ω, (2:ℝ)^(g σ)) := by positivity
  calc
    _ ≤ (exp m*(∑ σ ∈ Ω, (2:ℝ)^(g σ)))/(x.factorial:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left m₁ (exp_pos _).le).trans (mul_le_of_le_one_left n₁ m₂)
    _ ≤ _ := by
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left m₃ (exp_pos _).le).trans ?_
      rw [← mul_assoc,mul_comm (exp m),mul_assoc,← exp_add]
      have q : 0 ≤ topCoincidenceFactor x k b j := by unfold topCoincidenceFactor; positivity
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) q
      have e : -(1/(b:ℝ))*(K:ℝ) = -(K:ℝ)/b := by ring
      rw [e,neg_div,← add_assoc,← sub_eq_add_neg]
      exact add_le_add_right activity _

theorem topCoincidence_sum_le (A : Finset ℕ) {x k b : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hb : b ≤ x) {r : ℝ}
    (support : ∀ j ∈ A, 2*(b*j) ≤ x ∧ j ≤ k ∧ ((b*j:ℕ):ℝ) ≤ x*r) :
    ∑ j ∈ A, topCoincidenceFactor x k b j ≤ exp (topPoissonMean x k b*exp ((b:ℝ)*r)) := by
  let S := topPoissonMean x k b
  let t := (b:ℝ)*r
  have Sn : 0 ≤ S := by unfold S topPoissonMean; positivity
  have M := poissonMGF_hasSum S t
  have Msum := M.summable.sum_le_tsum A (fun j _ => show 0 ≤ poissonMass S j*exp (t*((j:ℝ)-S)) by
    unfold poissonMass; positivity)
  rw [M.tsum_eq] at Msum
  have p : ∑ j ∈ A, exp (-S)*topCoincidenceFactor x k b j ≤
      exp (t*S)*poissonMGF S t := by
    refine (sum_le_sum (g:=fun j => exp (t*S)*(poissonMass S j*exp (t*((j:ℝ)-S)))) (fun j hj => ?_)).trans ?_
    · obtain ⟨room,jk,rj⟩ := support j hj
      rw [topCoincidenceFactor_poisson hx hk (by omega : b*j ≤ x) hb jk]
      have a := topFactorialCorrection_coarse hx hk room hb jk rj
      have e : exp (t*S)*(poissonMass S j*exp (t*((j:ℝ)-S))) = poissonMass S j*exp (t*j) := by
        rw [mul_left_comm,← exp_add]
        congr 1
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by unfold poissonMass; positivity)
      simpa only [Nat.cast_mul,t,mul_right_comm (b:ℝ)] using a
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left Msum (exp_pos _).le
  rw [← mul_sum,← le_div_iff₀' (exp_pos (-S)),div_eq_mul_inv,← exp_neg] at p
  refine p.trans_eq ?_
  unfold poissonMGF
  rw [← exp_add,← exp_add]
  congr 1
  ring

end Response.Zigzag.Replica.FibreRepair
