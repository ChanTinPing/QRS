module

public import TrueFourCycleFreshShortSignedTrunkPowers
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The later artificial unrestricted extension repeats actual
incidence rows, with a positive h-normalizer and no replacement of
the original physical face by an abstract full-neighbor step. -/
def offFreshShortPhysicalTrunkWalk (G : Graph) (T : Finset Offer)
    (hw : ∀ τ∈T,Eligible G τ) (h : ℝ) (f : CutEdge G→ℝ) :
    ℕ → CutEdge G→ℝ
  | 0,e=>f e
  | k+1,e=>h⁻¹*∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e then
        offFreshShortPhysicalTrunkWalk G T hw h f k j
      else 0

theorem off_fresh_actual_short_trunk_walk_is_power
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (h : ℝ) (f : CutEdge G→ℝ) :
    ∀ k, offFreshShortPhysicalTrunkWalk G T hw h f k= ((physicalTransition G T hw h)^k) f := by
  intro k
  induction k with
  | zero => simp [offFreshShortPhysicalTrunkWalk]
  | succ k ih =>
    funext e
    have hStep (v : CutEdge G→ℝ) :
        physicalTransition G T hw h v e =
          h⁻¹*∑ τ : CutFace T,∑ j : CutEdge G,
            if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
              then v j else 0 := by
      rw [physicalTransition_by_triangles]
      simp only [smul_apply,Pi.smul_apply,smul_eq_mul,
        sum_apply,Finset.sum_apply,triangleBlock_coeff]
    rw [pow_succ']
    change offFreshShortPhysicalTrunkWalk G T hw h f (k + 1) e =
      physicalTransition G T hw h (((physicalTransition G T hw h)^k) f) e
    rw [hStep]
    simp only [offFreshShortPhysicalTrunkWalk,ih]

end
end JSP960.TrueFourCycle
