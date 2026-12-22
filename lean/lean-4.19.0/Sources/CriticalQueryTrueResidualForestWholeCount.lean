module

public import CriticalQueryTrueResidualForestInducedLog
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def ForestShape.edges (t : ForestShape) : ℕ := t.mass-t.width

theorem ForestShape.width_le_mass (t : ForestShape) : t.width≤t.mass := by
  induction t with
  | nil => decide
  | cons c s hc hs => simp only [ForestShape.width,ForestShape.mass]; omega

theorem ForestShape.edges_cons (c s : ForestShape) :
    (ForestShape.cons c s).edges=c.mass+s.edges := by
  have hs := s.width_le_mass
  change (1+c.mass+s.mass)-(s.width+1)=c.mass+(s.mass-s.width)
  omega

def forestWholeScale (N D : ℝ) (t : ForestShape) : ℝ := N^t.width*D^t.edges

theorem forest_whole_scale_cons (N D : ℝ) (c s : ForestShape) :
    forestWholeScale N D (.cons c s) = (N*D^c.mass)*forestWholeScale N D s := by
  unfold forestWholeScale
  rw [ForestShape.edges_cons,ForestShape.width,pow_succ,pow_add]
  ring

omit [DecidableEq X] in
/-- Simultaneous actual hom-count estimate for an entire labeled forest.
No independence is assumed for induced assignments: this theorem is only
for homomorphisms, before the separate previous-label obstruction cost. -/
theorem forest_whole_hom_log (H : Finset X) (G : SimpleGraph X) (D q : ℝ)
    (b : ℕ) (hN : 0<(H.card:ℝ)) (hD : 0<D)
    (hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hTree : ∀ c,c.maxWidth≤b →
      |Real.log ((∑ x ∈ H,forestHostHom H (forestAdjMatrix G) c x)/((H.card:ℝ)*D^c.mass))|≤
        (1+(c.mass:ℝ))*q)
    (t : ForestShape) (ht : t.maxWidth≤b) :
    |Real.log (((forestLabelings H G t none).card:ℝ)/forestWholeScale (H.card:ℝ) D t)|≤
      (t.mass:ℝ)*q := by
  have hH : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  induction t with
  | nil =>
    have h : (forestLabelings H G .nil none).card = 1 := Finset.card_singleton _
    simp [h,forestWholeScale,ForestShape.width,ForestShape.mass,ForestShape.edges]
  | cons c s hc hs =>
    have hcB : c.maxWidth≤b :=
      ((le_max_left c.maxWidth s.maxWidth).trans (le_max_right _ _)).trans ht
    have hsB : s.maxWidth≤b :=
      ((le_max_right c.maxWidth s.maxWidth).trans (le_max_right _ _)).trans ht
    rw [forest_labelings_card_no_parent,forest_whole_scale_cons, mul_div_mul_comm]
    have hPosS : 0<((forestLabelings H G s none).card:ℝ) := by
      exact_mod_cast card_pos.mpr (forest_labelings_nonempty H G hH hd s none trivial)
    have hPosC : 0<∑ x ∈ H,forestHostHom H (forestAdjMatrix G) c x := by
      rw [←forest_tree_card_total_hom]
      exact_mod_cast card_pos.mpr (forest_labelings_nonempty H G hH hd (.cons c .nil) none trivial)
    have hSc : 0<forestWholeScale (H.card:ℝ) D s := by unfold forestWholeScale; positivity
    rw [Real.log_mul (div_pos hPosC (by positivity)).ne' (div_pos hPosS hSc).ne']
    refine (abs_add_le _ _).trans ((add_le_add (hTree c hcB) (hs hsB)).trans_eq ?_)
    simp only [ForestShape.mass,Nat.cast_add,Nat.cast_one]
    ring

/-- Final local induced forest normalizer from the honest count budgets. -/
theorem forest_whole_induced_log (H : Finset X) (G : SimpleGraph X) (D q ε : ℝ)
    (t : ForestShape) (hN : 0<(H.card:ℝ)) (hD : 0<D)
    (hd : ∀ x ∈ H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hε : ε≤1/2)
    (hhom : |Real.log (((forestLabelings H G t none).card:ℝ)/forestWholeScale (H.card:ℝ) D t)|≤
      (t.mass:ℝ)*q)
    (hind : (1-ε)*((forestLabelings H G t none).card:ℝ)≤forestInducedCount H G t none ∅ ∧
      forestInducedCount H G t none ∅≤((forestLabelings H G t none).card:ℝ)) :
    0<forestInducedCount H G t none ∅ ∧
    |Real.log (forestInducedCount H G t none ∅/forestWholeScale (H.card:ℝ) D t)|≤
      (t.mass:ℝ)*q+2*ε := by
  have hH : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hZ : 0<((forestLabelings H G t none).card:ℝ) := by
    exact_mod_cast card_pos.mpr (forest_labelings_nonempty H G hH hd t none trivial)
  have hSc : 0<forestWholeScale (H.card:ℝ) D t := by unfold forestWholeScale; positivity
  exact ⟨(mul_pos (by linarith) hZ).trans_le hind.1,
    (forest_induced_log_relative _ _ _ ε hZ hSc hε hind.1 hind.2).trans (add_le_add_left hhom _)⟩

end
end JSP960.CriticalQuery.FixedSample
