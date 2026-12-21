module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# A finite penalty for arbitrarily many fixed point equations

Only the high-score set needs to be compact. No countability,
separation constant or modulus on a prescribed finite net is assumed.
-/

open scoped Classical
open Finset
noncomputable section
namespace Response.SATGraph

theorem finite_penalty {X I : Type} [TopologicalSpace X] {S : Set X}
    {F : X → ℝ} {r : I → X → ℝ} {B : ℝ} (hF : Continuous F)
    (hr : ∀ i, Continuous (r i)) (hS : IsCompact S)
    (h : ∀ x ∈ S, (∀ i, r i x = 0) → F x < B) :
    ∃ (u : Finset I) (κ : ℝ), 0 ≤ κ ∧ ∀ x ∈ S, F x ≤ B + κ * ∑ i ∈ u, (r i x)^2 := by
  let K := S ∩ {x | B ≤ F x}
  have hc : IsCompact K := hS.inter_right (isClosed_le continuous_const hF)
  by_cases hk : K.Nonempty
  · obtain ⟨u,hu⟩ := hc.elim_finite_subcover (fun i => {x | r i x ≠ 0})
      (fun i => (isClosed_eq (hr i) continuous_const).isOpen_compl) (by
        intro x hx
        by_contra hno
        apply (not_lt.mpr hx.2) (h x hx.1 _)
        intro i
        by_contra hn
        exact hno (Set.mem_iUnion.mpr ⟨i,hn⟩))
    let g (x : X) := ∑ i ∈ u, (r i x)^2
    have hg : Continuous g := continuous_finsetSum _ fun i _ => (hr i).pow 2
    obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hk hg.continuousOn
    obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hk hF.continuousOn
    obtain ⟨i,hui,hri⟩ := Set.mem_iUnion₂.mp (hu ha)
    have hpos : 0 < g a := sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hui,sq_pos_of_ne_zero hri⟩
    have hnn : 0 ≤ F b - B := sub_nonneg.mpr hb.2
    have hg0 : 0 ≤ (F b - B) / g a := div_nonneg hnn hpos.le
    refine ⟨u,(F b - B) / g a,hg0,fun x hx => ?_⟩
    rw [add_comm,← sub_le_iff_le_add]
    by_cases hy : B ≤ F x
    · have hz : x ∈ K := ⟨hx,hy⟩
      refine (sub_le_sub (hmax hz) le_rfl).trans ?_
      exact (div_mul_cancel₀ _ hpos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (hmin hz) hg0)
    · exact (sub_nonpos.mpr (le_of_not_ge hy)).trans
        (mul_nonneg hg0 (sum_nonneg fun _ _ => sq_nonneg _))
  · refine ⟨∅,0,le_rfl,fun x hx => ?_⟩
    rw [zero_mul,add_zero]
    exact le_of_not_ge (fun hy => hk ⟨x,hx,hy⟩)

end Response.SATGraph
