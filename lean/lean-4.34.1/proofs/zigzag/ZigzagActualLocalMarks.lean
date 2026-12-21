module

public import ZigzagMarkOccupancy
public import ZigzagSparseExtraction
@[expose] public section

/-! The local exponential moment for the actual pair of top-class
placements, with independent two-point vertex marks. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x k b : ℕ}

def vertexMarkProductMass (r : ℝ) (bits : Fin x → Bool × Bool) : ℝ :=
  ∏ v, pairMarkMass r (bits v)

theorem localPartitionFactor_joint (r : ℝ) (z : Fin x → ℝ) (s : ℝ) :
    (∏ v, localPartitionFactor r (z v) s) =
      ∑ bits : Fin x → Bool × Bool, vertexMarkProductMass r bits * exp (∑ v, localMark r (z v) s (bits v)) := by
  unfold localPartitionFactor markMean vertexMarkProductMass
  simp only [prod_univ_sum,exp_sum,← prod_mul_distrib]
  simp

def actualMarkMean (x k b : ℕ) : ℝ := (b:ℝ)*topPoissonMean x k b/x

theorem actualMarkMean_nn (x k b : ℕ) : 0 ≤ actualMarkMean x k b := by unfold actualMarkMean topPoissonMean; positivity

theorem actualMarkMean_le {P : Finset (Finset (Fin x))}
    (hp : (P : Set (Finset (Fin x))).PairwiseDisjoint id) (hcard : P.card = k)
    (hb : ∀ D ∈ P, D.card = b) (hx : 0 < x) (hk : 0 < k) : actualMarkMean x k b ≤ topTilt x k b := by
  have room : b*k ≤ x := by
    have covered : (topVertices P).card = b*k := by
      rw [topVertices_card_of_disjoint hp hb,hcard]
    have bound := card_le_univ (topVertices P)
    rwa [covered,Fintype.card_fin] at bound
  have β : 0 ≤ topTilt x k b := by unfold topTilt topPoissonMean; positivity
  have eq : topPoissonMean x k b = topTilt x k b * (k:ℝ) := by
    unfold topTilt
    rw [div_mul_cancel₀ _ (by positivity)]
  unfold actualMarkMean
  rw [eq]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  calc
    _ = topTilt x k b*((b:ℝ)*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast room) β

set_option maxHeartbeats 1000000 in
/-- The high-side local log factor with the actual overlap of the two
unions of top classes and the actual number of common top classes. -/
theorem actualLocalMarks_error (P Q : Finset (Finset (Fin x))) (hx : 0 < x) (hk : 0 < k) (hb : 0 < b)
    (hp : (P : Set (Finset (Fin x))).PairwiseDisjoint id) (hq : (Q : Set (Finset (Fin x))).PairwiseDisjoint id)
    (cardP : P.card = k) (cardQ : Q.card = k) (size : ∀ D ∈ P ∪ Q, D.card = b)
    (small : 32*topTilt x k b*(b:ℝ)^2 ≤ 1) :
    let s := actualMarkMean x k b
    let β := topTilt x k b
    let N := (2*k-(P ∩ Q).card:ℕ)
    let D := ((topVertices P ∩ topVertices Q).card-b*(P ∩ Q).card:ℕ)
    |log (∑ bits : Fin x → Bool × Bool, vertexMarkProductMass (4*b) bits *
        exp (∑ v, localMark (4*b) (s-β*vertexOccupancy (P ∪ Q) v) s (bits v))) -
      ((3/2:ℝ)*x*s^2-2*s*β*(b*N)+β^2*((b*N:ℝ)+2*D))| ≤ 4*x*(32*β*(b:ℝ)^2)^3 := by
  intro s β N D
  rw [← localPartitionFactor_joint (x:=x) (4*b) (fun v => s-β*vertexOccupancy (P ∪ Q) v) s]
  have hle : s ≤ β := actualMarkMean_le (P:=P) hp cardP (fun A hA => size A (mem_union_left _ hA)) hx hk
  have hc : ∀ v : Fin x, vertexOccupancy (P ∪ Q) v ≤ 2 := occupancy_union_bound hp hq
  have h := localMark_partialLog_le (x:=x) (b:=b) (s:=s) (β:=β) hb (actualMarkMean_nn x k b)
    hle (vertexOccupancy (P ∪ Q)) hc small
  obtain ⟨h₁,h₂⟩ := occupancy_union_sums hp hq size
  have card : (P ∪ Q).card = N := by
    have hc := card_union_add_card_inter P Q
    rw [cardP,cardQ] at hc
    unfold N
    omega
  have h₁' : (∑ v : Fin x, (vertexOccupancy (P ∪ Q) v:ℝ)) = (b:ℝ)*N := by
    rw [card] at h₁
    exact_mod_cast h₁
  have h₂' : (∑ v : Fin x, (vertexOccupancy (P ∪ Q) v:ℝ)^2) = (b:ℝ)*N+2*D := by
    rw [card] at h₂
    change (∑ v, (vertexOccupancy (P ∪ Q) v)^2) = b*N+2*D at h₂
    exact_mod_cast h₂
  change |log (∏ v : Fin x, localPartitionFactor (4*b) (s-β*vertexOccupancy (P ∪ Q) v) s) -
    ((3/2:ℝ)*x*s^2-2*s*β*(∑ v, (vertexOccupancy (P ∪ Q) v:ℝ)) +
      β^2*(∑ v, (vertexOccupancy (P ∪ Q) v:ℝ)^2))| ≤ _ at h
  rwa [h₁',h₂'] at h

end Response.Zigzag.Replica.FibreRepair
