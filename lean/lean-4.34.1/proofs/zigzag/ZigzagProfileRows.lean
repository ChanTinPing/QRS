module

public import ZigzagProfileTrials
public import ZigzagRepairNextRare
public import ZigzagRepairNextLowSetup
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k m : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}
variable {i : batch G b m q} {r : Trial G b k plenty}

theorem Row.size (a : Row i f w r) : r.V.card = sites n b q := by
  rw [a.residue,sizes_of_batch i.property]

theorem Row.volume (a : Row i f w r) : Witness.points r.P = sites n b q := by
  rw [Witness.points_eq a.shape.dis,(mem_filter.mp r.partition).2.2.1]
  exact a.size

theorem Row.data (a : Row i f w r) (hb : 2 ≤ b) :
    OnResidue r.P r.V (sites n b q) (b-1) (f (b-1)) (edgeNumber b f) := by
  rw [← a.size]
  exact residue_data hb r.partition a.hist

theorem Row.same {s : Trial G b k plenty} {j : batch G b m q}
    (a : Row i f w r) (d : Row j f w s) (u : ℕ) :
    (Witness.classes r.P u).card = (Witness.classes s.P u).card := by
  by_cases h : u ∈ Ico 1 b
  · exact (a.hist u h).trans (d.hist u h).symm
  have hz (z : Trial G b k plenty) : Witness.classes z.P u = ∅ := by
    rw [Witness.classes,filter_eq_empty_iff]
    intro D hD he
    apply h
    rw [← he]
    exact (mem_filter.mp (mem_powerset.mp (mem_filter.mp z.partition).1 hD)).2
  rw [hz r,hz s]

theorem Row.big (a : Row i f w r) : (n:ℝ) ≤ 2*sites n b q := by
  have hp : 9499*n ≤ 10000*r.V.card := r.size
  rw [a.size] at hp
  exact_mod_cast (show n ≤ 2*sites n b q by omega)

theorem Row.neighbors {A : batch G b m q → Trial G b k plenty}
    (p : ∀ i, Row i f w (A i)) (hb : 50 ≤ b)
    (hm : 10000*m*(b+1) ≤ n) (hg : G ∉ Distance.exceptional n b) (i : batch G b m q) :
    nearby (A i).V (fun j => (A j).V) (fun _ => ((batch G b m q).card:ℝ)⁻¹) ≤
      2 / (batch G b m q).card := by
  have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right m
    (show 100 ≤ 10000 by decide))).trans hm
  simp_rw [fun j => (p j).residue]
  exact Distance.all_batches hb ht hg q i

#print axioms Row.neighbors
end Response.Zigzag.Replica.Profile
