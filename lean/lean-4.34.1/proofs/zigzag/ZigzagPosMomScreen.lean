module

public import ZigzagPosMomReference
public import ZigzagRepairNextOccupancy
@[expose] public section

/-! Combining the one-sided combinatorial screen with the common
count cut. Nothing is changed in the uncensored reference law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f g m : ℕ} {P Q : Finset (Block x)} {D r z κ ε : ℝ}

def screened (b k f g m : ℕ) (D z κ r : ℝ) (P : Finset (Block x)) (G : Graph x) :=
  if Witness.Screen (fun U => U.card ≤ b) P b g m D G then
    clip b k f P z κ r G/highGraphSingleBenchmark x k b f else 0

theorem screened_bounds (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    (g m : ℕ) (D z κ r : ℝ) (P : Finset (Block x)) (G : Graph x) :
    let R := screened b k f g m D z κ r P G
    0 ≤ R ∧ R ≤ uncut b k f P G ∧
    R ≤ gated b r (mix b k P (rawTilt x f)) G/highGraphSingleBenchmark x k b f ∧
    R ≤ cutoff x b k z κ/highGraphSingleBenchmark x k b f := by
  intro R
  obtain ⟨nn,u,v,w⟩ := clip_bounds hb k f P z κ r G
  have a : 0 ≤ R ∧ R ≤ clip b k f P z κ r G/highGraphSingleBenchmark x k b f := by
    have q := div_nonneg nn bp.le
    unfold R screened
    split
    · exact ⟨q,le_rfl⟩
    exact ⟨le_rfl,q⟩
  exact ⟨a.1,a.2.trans (div_le_div_of_nonneg_right w bp.le),
    a.2.trans (div_le_div_of_nonneg_right v bp.le),a.2.trans (div_le_div_of_nonneg_right u bp.le)⟩

theorem screened_support (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    {G : Graph x} (nz : screened b k f g m D z κ r P G ≠ 0) :
    Witness.Screen (fun U => U.card ≤ b) P b g m D G ∧ Disjoint G.val (internal P) ∧ r ≤ Y b G := by
  have q := screened_bounds hb bp g m D z κ r P G
  have pos := lt_of_le_of_ne q.1 (Ne.symm nz)
  refine ⟨?_,?_,?_⟩
  · by_contra bad
    exact nz (by unfold screened;rw [ite_eq_right bad])
  · by_contra bad
    have zero : uncut b k f P G = 0 := by
      simp [uncut,integratedHighWeight,markMean,highMarkedTerm,MarkedTerm.weight,fieldTerm,
        Zigzag.miss,bad]
    exact (pos.trans_le q.2.1).ne (zero.symm)
  by_contra bad
  have e := pos.trans_le q.2.2.1
  simp [gated,step,bad] at e

theorem compatible (hb : 0 < b) (bp : 0 < highGraphSingleBenchmark x k b f)
    (p : Witness.Shape P b g) (q : Witness.Shape Q b g) (hm : 2 ≤ m)
    {G : Graph x} (nz : screened b k f g m D z κ r P G ≠ 0)
    (nv : screened b k f g m D z κ r Q G ≠ 0) : Witness.Separated P Q m D := by
  obtain ⟨a,u,_⟩ := screened_support hb bp nz
  obtain ⟨d,v,_⟩ := screened_support hb bp nv
  exact a.separated d p q hm p.cap q.cap u v

theorem screened_lower {n : ℕ} {V : Block n} {h : V.card = x}
    (a : Absent h b k f P ε) (hb : 0 < b) (geo : Witness.Geometry x b g m D)
    (p : Witness.Shape P b g)
    (lo : (tail x b r-4*ε)*highGraphSingleBenchmark x k b f ≤ finiteMean (clip b k f P z κ r)) :
    tail x b r-4*ε-8/D ≤ finiteMean (screened b k f g m D z κ r P) := by
  let B := highGraphSingleBenchmark x k b f
  let C := (Fintype.card (Graph x):ℝ)
  let L (U : Block x) := U.card ≤ b
  have e := (a.input hb).screen_loss geo p
  have point (G : Graph x) :
      clip b k f P z κ r G/C/B ≤ screened b k f g m D z κ r P G/C+
        (if Witness.Screen L P b g m D G then 0 else uncut b k f P G/C) := by
    unfold screened
    unfold L
    split
    · exact le_of_eq (by ring)
    rw [zero_div,zero_add,div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (clip_bounds hb k f P z κ r G).2.2.2
      a.positive.le) (by unfold C; positivity)
  have cmp := sum_le_sum (s:=univ) (fun G _ => point G)
  rw [sum_add_distrib,← sum_div,← sum_div,← sum_div] at cmp
  have t := cmp.trans (add_le_add le_rfl e)
  exact sub_le_iff_le_add.mpr (((le_div_iff₀ a.positive).mpr lo).trans t)

#print axioms screened_lower
end CountGate

end Response.Zigzag.Replica.FibreRepair
