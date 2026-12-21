module

public import ZigzagTransBulk
public import ZigzagPosMomSide
@[expose] public section

open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {Q : Finset (Block n)} {x f j c : ℕ} {W : Block n}

def columnLoss (V : Block n) (P Q : Finset (Block n)) :=
  ∑ j, (byColumn cellColumn (slotCells V P Q) (activity V P Q) j)^2/2

set_option maxHeartbeats 600000 in
theorem total_error (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (hc : 3 ≤ c) (hx : c < x) (hg : highCharge x c x ≤ bulk x c) :
    let A := restrictRows V P
    (∑ i ∈ slotCells V A Q, activity V A Q i) + columnLoss V A Q ≤
      localT x f * (internal P ∩ inside V).card + chargeError x c := by
  intro A
  let C := slotCells V A Q
  let a := activity V A Q
  have ev := hq.size
  have hr : (topBlocks A c).card ≤ x := by
    rw [show A = restrictRows V P from rfl,restrictRows_top V P hp.cap]
    exact (card_le_card (filter_subset _ _)).trans (hp.top.trans_le (hp.top_le (by omega)))
  have ht := charge_total V A Q hc (by omega) (restrictRows_subset V P) hq.sub
    (restrictRows_card_le V P hp.cap) hq.cap (restrictRows_disjoint V P hp.dis) hq.dis
    hr (hq.top.trans_le (hq.top_le (by omega)))
  have Z : ∑ i ∈ C, a i ≤ pairCharge V A (pairColumns (fun j : Q => j.val)) + bulk x c :=
    ht.trans (add_le_add le_rfl (by rw [ev]; exact hg))
  have hr' : ((internal P ∩ inside V).card:ℝ) ≤ x*(c:ℝ) :=
    (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq hp.edges)).trans hp.edge_le
  have total := Z
  unfold pairCharge A at total
  rw [local_pairs V hp.dis,pairColumns_eq_internal Q hq.dis,hq.edges,ev] at total
  have upper := total.trans (add_le_add (pair_bound (by omega : 0 < x) hr' hq.edge_le) le_rfl)
  have lim (i : Q) : byColumn cellColumn C a i ≤ 2*(c:ℝ)^3/x + bulk x c := by
    refine (charge_max V A Q i Z).trans (add_le_add ?_ le_rfl)
    unfold pairCharge A
    rw [local_pairs V hp.dis,ev]
    exact pair_spot (by omega) hr' (hq.cap _ i.property)
  have e := charge_column_square cellColumn C a (activity_nn V A Q)
    (add_nonneg (by positivity) (bulk_nn _ _)) lim upper
  unfold chargeError
  rw [← add_assoc]
  exact add_le_add (total.trans (add_le_add (local_pair_cost (by omega)) le_rfl)) e

#print axioms total_error

end Response.Zigzag.Replica.FibreRepair.Transition
end
