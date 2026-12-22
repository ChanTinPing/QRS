module

public import BookPrivateCavitySameMStaticCoefficientLimit
public import BookPrivateCavitySameMStaticFiniteMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rootWithinColor (A : V→V→Bool) (m : ℝ) (u v : V) (comp : V→V) : ℝ :=
  ∑ z∈withinTipPairs A u v comp,globalTipWeight A u v m z

noncomputable def rootCrossColor (A : V→V→Bool) (m : ℝ) (u v : V) (comp : V→V) : ℝ :=
  ∑ z∈crossTipPairs A u v comp,globalTipWeight A u v m z

theorem root_within_path_error (A : V→V→Bool) (m : ℝ) (u v : V) (comp : V→V)
    (r : ℕ) (hC : ∀ x y,y∈xorNeighborhood A u v x→comp x=comp y) (target : ℝ) :
    |rootWithinColor A m u v comp-target| ≤
      |(∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w)-target|+
      (nearPairDuplicateMass A u v m r +
       ∑ z∈withinTipPairs A u v comp \ xorNearPairs A u v r,|globalTipWeight A u v m z|) := by
  let S := ∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w
  have h := path_near_within_error A u v m r comp hC
  change |rootWithinColor A m u v comp-S|≤_ at h
  calc
    _ = |(S-target)+(rootWithinColor A m u v comp-S)| := by congr 1; ring
    _ ≤ |S-target|+|rootWithinColor A m u v comp-S| := abs_add_le _ _
    _ ≤ _ := add_le_add_right h _

/-- The true graph can pay its finite-path root errors; the static law only needs to
pay within-component tails, cross-component fluctuations, and duplicated paths. -/
theorem physicalColor_rootwise_abs (A : V→V→Bool) (comp : V→V→V→V)
    (t : V→V→ℝ) :
    |4*physicalFullColor A-∑ u,∑ v,t u v| ≤
      ∑ u,∑ v,(|rootWithinColor A (physicalColorCenter A) u v (comp u v)-t u v|+
        |rootCrossColor A (physicalColorCenter A) u v (comp u v)|) := by
  have h : 4*physicalFullColor A=
      (∑ u,∑ v,rootWithinColor A (physicalColorCenter A) u v (comp u v))+
      (∑ u,∑ v,rootCrossColor A (physicalColorCenter A) u v (comp u v)) := by
    unfold physicalFullColor physicalColorCenter rootWithinColor rootCrossColor
    dsimp only
    rw [mul_comm,div_mul_cancel₀ _ (by norm_num : (4:ℝ)≠0)]
    exact fullColor_pair_split A _ comp
  rw [h]
  have he : (∑ u,∑ v,rootWithinColor A (physicalColorCenter A) u v (comp u v))+
        (∑ u,∑ v,rootCrossColor A (physicalColorCenter A) u v (comp u v))-(∑ u,∑ v,t u v)=
      ∑ u,∑ v,((rootWithinColor A (physicalColorCenter A) u v (comp u v)-t u v)+
        rootCrossColor A (physicalColorCenter A) u v (comp u v)) := by
    simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _=> ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _=> ?_)
  exact abs_add_le _ _

end JSP960.BookPrivateCavity.SameM
