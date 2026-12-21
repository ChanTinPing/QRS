module

public import ZigzagRepairNextSiteBudget
public import ZigzagTransDegreeWindow
public import ZigzagPosMomLedger
public import ZigzagMenuMean
public import ZigzagMenuQualified
@[expose] public section

/-! Simultaneous placement hypotheses on all trial residues, including
the graph-dependent mean estimate and retained normalizer. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

variable {I : Type} [Fintype I] {δ R ε : ℝ} {x t f : ℕ}

open Filter
open scoped Topology
variable {η : ℝ} {u a : ℕ → ℕ}

structure SiteTypical (G : Graph n) (b : ℕ) : Prop where
  typical : Typical G b
  clip : Clipping n b
  degree : Degree (Zigzag.holes (seen G b)) (maxDegree n)
  mean : ∀ V P k, Placement V P (sector (seen G b) V) b k →
    949*n ≤ 1000*V.card → Discrepancy (seen G b) V P

theorem site_typical_rare (h : Peak u a (4/3))
    (typ : rare (u:=u) fun i => univ.filter (fun G : Graph (u i) => ¬ Typical G (a i))) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) => ¬ SiteTypical G (a i)) := by
  obtain ⟨_,bad,fee⟩ := typical_mean h
  refine rare.sub (typ.add ((rare_degree h).add bad)) ?_
  filter_upwards [fee,clipping_window h] with i hm hc G hg
  by_contra ho
  simp only [mem_union,not_or] at ho
  apply (mem_filter.mp hg).2
  refine ⟨?_,hc,?_,hm G ho.2.2⟩
  · exact of_not_not fun h => ho.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact of_not_not fun h => ho.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem SiteTypical.prepare (t : SiteTypical G (c+1)) (A : Trial G (c+1) K room)
    (p : Shape A.P c g) (width : 949*n ≤ 1000*A.V.card) :
    Placement A.V A.P (sector (seen G (c+1)) A.V) (c+1) A.k ∧
    Supports (seen G (c+1)) A.V A.P ∧ Discrepancy (seen G (c+1)) A.V A.P := by
  have hk : A.k ≤ n := (mem_filter.mp A.partition).2.1.ge.trans p.size
  have hh : sector (seen G (c+1)) A.V ⊆ Zigzag.holes (seen G (c+1)) := inter_subset_left
  have size : (3:ℝ)*n/4 ≤ A.V.card := by
    have hn : (949:ℝ)*n ≤ 1000*A.V.card := by exact_mod_cast width
    linarith only [hn,Nat.cast_nonneg (α:=ℝ) n]
  have place : Placement A.V A.P (sector (seen G (c+1)) A.V) (c+1) A.k :=
    ⟨A.partition,size,hk,inter_subset_right,t.degree.mono hh,
      (Nat.cast_le.mpr (card_le_card hh)).trans t.typical.holes⟩
  exact ⟨place,kept_lower t.clip place width hh t.typical.dirt,t.mean _ _ _ place width⟩

#print axioms site_typical_rare
#print axioms SiteTypical.prepare
end Transition

end Response.Zigzag.Replica.FibreRepair
