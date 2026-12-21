module

public import ZigzagTopPlacementGeometry
public import ZigzagResidualActivity
@[expose] public section

/-! Actual small-occupancy high-side pair placement contribution.
The top-union tilt and the ordinary pair activity cancel the two
deterministic terms in the envelope. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def highPlacementWeight {x : ℕ} (V : Finset (Fin x)) (rows cols : Finset (Finset (Fin x)))
    (k b : ℕ) (σ : Equiv.Perm V) : ℝ :=
  (2:ℝ)^(cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ)) *
    highPairMarkRatio (topBlocks rows b ∪ Slots.rename σ.symm (topBlocks cols b)) k b

def placementEdgeExponent {X : Type} [DecidableEq X] (V : Finset X) (rows cols : Finset (Finset X)) : ℝ :=
  2*(pairRows V (fun i : rows => i.val):ℝ)*(pairColumns (fun i : cols => i.val):ℝ)/(V.card:ℝ)^2

theorem highMarkLeading_overlap {x k b : ℕ} (hk : 0 < k) (P Q : Finset (Finset (Fin x))) :
    highMarkLeading P Q k b =
      topPairExponent x k b (P ∩ Q).card+
        2*(topTilt x k b)^2*((topVertices P ∩ topVertices Q).card:ℝ)-
        2*(topTilt x k b)^2*((b:ℝ)*k)^2/x := by
  let S := topPoissonMean x k b
  let β := topTilt x k b
  have e : S = β*k := by unfold β topTilt; rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  unfold highMarkLeading topPairExponent
  change -S+2*β*(P ∩ Q).card-β*S+2*β^2*(topVertices P ∩ topVertices Q).card-
    (5/2:ℝ)*((b:ℝ)^2*S^2/x) =
    (2*β*(P ∩ Q).card-S-β*S-(b:ℝ)^2*S^2/(2*x)) + 2*β^2*(topVertices P ∩ topVertices Q).card -
    2*β^2*((b:ℝ)*k)^2/x
  rw [e]
  ring

set_option maxHeartbeats 900000 in
theorem highPlacementPair_small {x b k j K : ℕ} (hx : 0 < x) (hb : 2 ≤ b) (hk : 0 < k)
    (rows cols : Finset (Finset (Fin x)))
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b)
    (rdis : (rows : Set (Finset (Fin x))).PairwiseDisjoint id)
    (cdis : (cols : Set (Finset (Fin x))).PairwiseDisjoint id)
    (rk : (topBlocks rows b).card = k) (ck : (topBlocks cols b).card = k)
    (Ω : Finset (Equiv.Perm (univ : Finset (Fin x)))) (hK : 2*(b*j+K) ≤ x)
    (co : ∀ σ ∈ Ω, (topMatches (univ : Finset (Fin x)) (topBlocks rows b) (topBlocks cols b) σ).card = j)
    (occ : ∀ σ ∈ Ω, cellOccupancy (remainingCells (univ : Finset (Fin x)) rows cols b σ) ≤ K)
    (tilt : 2*(topTilt x k b)^2 ≤ 1) {err : ℝ}
    (bound : ∀ σ ∈ Ω,
      let P := topBlocks rows b
      let Q := Slots.rename σ.symm (topBlocks cols b)
      log (highPairMarkRatio (P ∪ Q) k b) ≤ highMarkLeading P Q k b + err) :
    exp (-placementEdgeExponent (univ : Finset (Fin x)) rows cols) *
      (∑ σ ∈ Ω, highPlacementWeight (univ : Finset (Fin x)) rows cols k b σ)/(x.factorial:ℝ) ≤
      topCoincidenceFactor x k b j * exp (topPairExponent x k b j+err+
        (residualActivity (univ : Finset (Fin x)) rows cols b-placementEdgeExponent (univ : Finset (Fin x)) rows cols)+
          (2*(((b*j:ℕ):ℝ)+K)*K/x+3*(2*(topTilt x k b)^2)*(((b*j:ℕ):ℝ)+K)+(2*(topTilt x k b)^2)^2*x)) := by
  let V : Finset (Fin x) := univ
  let P := topBlocks rows b
  let Q := topBlocks cols b
  let B := topVertices P
  let H := topVertices Q
  let edge := placementEdgeExponent V rows cols
  let t := 2*(topTilt x k b)^2
  let main := topPairExponent x k b j+err-t*((b:ℝ)*k)^2/x
  have xV : V.card = x := by simp [V]
  have rp : (P : Set (Finset (Fin x))).PairwiseDisjoint id :=
    fun D hD E hE ne => rdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne
  have cp : (Q : Set (Finset (Fin x))).PairwiseDisjoint id :=
    fun D hD E hE ne => cdis (mem_filter.mp hD).1 (mem_filter.mp hE).1 ne
  have Bcard : B.card = b*k := by
    rw [topVertices_card_of_disjoint rp (fun D hd => (mem_filter.mp hd).2),rk]
  have Hcard : H.card = b*k := by
    rw [topVertices_card_of_disjoint cp (fun D hd => (mem_filter.mp hd).2),ck]
  have βsmall : topTilt x k b < 1 := by
    by_contra! h
    nlinarith only [tilt,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ topTilt x k b+1 by linarith)]
  have point (σ : Equiv.Perm V) (hs : σ ∈ Ω) :
      highPlacementWeight V rows cols k b σ ≤ exp main*(exp (t*slotOverlap V B H σ) *
        (2:ℝ)^(cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ))) := by
    have kp : 0 < highPairMarkRatio (P ∪ Slots.rename σ.symm Q) k b := by
      unfold highPairMarkRatio highMarkedMass
      exact div_pos (highMarkMean_exp_pos (by omega) _) (pow_pos (sub_pos.mpr βsmall) _)
    have h := bound σ hs
    change log (highPairMarkRatio (P ∪ Slots.rename σ.symm Q) k b) ≤ _ at h
    rw [highMarkLeading_overlap hk,← topMatches_eq_inter_rename V,co σ hs,
      ← slotOverlap_topVertices V] at h
    have hm : log (highPairMarkRatio (P ∪ Slots.rename σ.symm Q) k b) ≤ main+t*slotOverlap V B H σ := by
      unfold main t
      linarith only [h]
    have e := (log_le_iff_le_exp kp).mp hm
    unfold highPlacementWeight
    rw [exp_add] at e
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by ring)
  have m := actual_sparse_placement_small V B H rows cols (b:=b) (j:=j) (K:=K)
    (by rwa [xV]) (subset_univ _) (subset_univ _) hb (by rwa [xV]) (fun D _ => subset_univ D)
    rCap cCap rdis cdis (rk.trans ck.symm) Ω co occ (by positivity) tilt
  rw [xV,rk,Bcard,Hcard,Nat.cast_mul] at m
  change exp (-edge)*(∑ σ ∈ Ω, highPlacementWeight V rows cols k b σ)/(x.factorial:ℝ) ≤ _
  calc
    _ ≤ exp (-edge)*(∑ σ ∈ Ω, exp main*(exp (t*slotOverlap V B H σ)*
      (2:ℝ)^(cellPairCount (activeCells V (fun i : rows => i.val) (fun i : cols => i.val) σ))))/(x.factorial:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum point) (exp_pos _).le) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc,mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq ?_
      rw [← mul_assoc,mul_comm _ (topCoincidenceFactor x k b j),mul_assoc,← exp_add,← exp_add]
      congr 2
      unfold main edge t
      ring

end Response.Zigzag.Replica.FibreRepair
