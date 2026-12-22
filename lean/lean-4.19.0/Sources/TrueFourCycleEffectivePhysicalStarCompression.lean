module

public import TrueFourCycleEffectivePhysicalStarMatrix
public import TrueFourCycleEffectiveSignedColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem effective_physical_star_degree
    (g : Graph) (hsorted : ∀ e∈g.toFinset, e.1<e.2) (u : GraphVertex g) :
    incidenceDegree (graphLeft g) (graphRight g) u =
      (Fintype.card (effectivePhysicalSpoke g u) : ℝ) := by
  classical
  unfold incidenceDegree
  have hNo (e : CutEdge g) : graphLeft g e ≠ graphRight g e :=
    fun h => (hsorted e.1 e.2).ne (congrArg Subtype.val h)
  simp_rw [←starMark_eq_add _ _ hNo, graphStarMark]
  rw [← Finset.sum_filter]
  simp [Fintype.card_subtype, effectivePhysicalSpoke]

theorem effective_physical_star_mean_entry
    (g : Graph) (hsorted : ∀ e∈g.toFinset, e.1<e.2) (u : GraphVertex g)
    (e f : effectivePhysicalSpoke g u) :
    resourceOpEuclidean (maxStarMean (graphLeft g) (graphRight g) u)
      (EuclideanSpace.single f.1 1) e.1 =
      (Fintype.card (effectivePhysicalSpoke g u) : ℝ)⁻¹ := by
  simp only [resourceOpEuclidean, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    resourceEuclidean_coord, maxStarMean_coord, resourceEuclidean_symm_coord,
    graphStarMark, e.property, ite_true]
  classical
  rw [effective_physical_star_degree g hsorted u]
  simp [PiLp.single_apply, f.property]

theorem effective_physical_star_discrepancy
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset, e.1<e.2)
    (D : ℝ) (u : GraphVertex g) (x : effectivePhysicalSpoke g u → ℝ) :
    vectorTwoNorm ((effectivePhysicalLink g u D-flatLinkMatrix) *ᵥ x) ≤
      ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖ *
        vectorTwoNorm x := by
  let p := fun e : CutEdge g=>endpointOf e.1 u.1
  let T := localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u
  let M : Matrix (CutEdge g) (CutEdge g) ℝ :=
    fun i j=>T (EuclideanSpace.single j 1) i
  let y := (EuclideanSpace.equiv (effectivePhysicalSpoke g u) ℝ).symm x
  have hL := effective_euc_compression_operator_bound p T y
  have hCoordinates (i : Subtype p) :
      effectiveEucRestrict p (T (effectiveEucZeroFill p y)) i =
        ((effectivePhysicalLink g u D-flatLinkMatrix) *ᵥ x) i := by
    rw [effective_euc_compressed_coordinates p T M (eucOperator_expand T), Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change T (EuclideanSpace.single j.1 1) i.1 * x j = _
    change (localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) u
      (EuclideanSpace.single j.1 1) i.1 -
      resourceOpEuclidean (maxStarMean (graphLeft g) (graphRight g) u)
        (EuclideanSpace.single j.1 1) i.1) * x j = _
    rw [effective_physical_link_on_spokes g os hw hpool hsorted D u,
      effective_physical_star_mean_entry g hsorted u]
    rfl
  have hY (i : effectivePhysicalSpoke g u) : y.ofLp i = x i := rfl
  simpa only [EuclideanSpace.norm_eq, hCoordinates, hY, Real.norm_eq_abs, sq_abs, vectorTwoNorm, T]
    using hL

#print axioms effective_physical_star_discrepancy
end
end JSP960.TrueFourCycle
