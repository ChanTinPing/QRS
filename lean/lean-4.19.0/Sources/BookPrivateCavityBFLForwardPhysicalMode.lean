module

public import BookPrivateCavityBFLForwardTrueMode
public import BookPrivateCavityBFLForwardPhysicalGate
public import BookPrivateCavityPhysicalLinkDrift
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

theorem actual_link_row_sum (g : Graph) (os : Finset Offer)
    (hw : ∀ a∈os,Eligible g a) (D : ℝ) (x : GraphVertex g) (e : CutEdge g) :
    let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x;
    ∑ j, A (EuclideanSpace.single j 1) e =
      if endpointOf e.1 x.1 then (((physicalCatalog g os hw).offers e).card:ℝ)/D else 0 := by
  let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
  let one : EuclideanSpace ℝ (CutEdge g) := resourceEuclidean (fun _ => 1)
  let u := starUnitVector (graphLeft g) (graphRight g) x
  let m := starMark (graphLeft g) (graphRight g) x
  let b := (Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (graphDegree_pos g x))
  have hmask : starMask (graphLeft g) (graphRight g) x u =
      b • starMask (graphLeft g) (graphRight g) x one := by
    ext i
    simp only [starMask_coord,PiLp.smul_apply,smul_eq_mul,u,starUnitVector,
      resourceEuclidean_coord,one,b,mul_one]
    ring_nf
    rw [starMark_sq]
  have hu : A u = b • A one := by
    simp only [A,localLinkOp,ContinuousLinearMap.comp_apply,hmask,map_smul]
  have hSum : A one e = ∑ j, A (EuclideanSpace.single j 1) e := by
    rw [eucOperator_expand]
    simp [one,resourceEuclidean_coord]
  have h := physicalLink_starUnit_coord g os hw D x e
  change A u e = u e * ((physicalCatalog g os hw).offers e).card / D at h
  rw [hu,PiLp.smul_apply,smul_eq_mul] at h
  change b*(A one e) = (b*m e)*((physicalCatalog g os hw).offers e).card /D at h
  have he := (mul_right_inj' hb.ne').mp (by calc
    b*(A one e) = _ := h
    _ = b*(m e*((physicalCatalog g os hw).offers e).card/D) := by ring)
  change (∑ j, A (EuclideanSpace.single j 1) e) = _
  rw [← hSum,he]
  by_cases hh : endpointOf e.1 x.1 <;> simp [m,graphStarMark,hh]

theorem physical_link_true_mode (g : Graph) (os : Finset Offer)
    (hw : ∀ a∈os,Eligible g a) (D eps : ℝ) (x : GraphVertex g)
    (hn : ∀ e : CutEdge g, e.1.1 ≠ e.1.2) (he : 0 ≤ eps) (he' : eps < 1/2)
    (hC : ‖localLinkDiscrepancy (physicalTransition g os hw D)
      (graphLeft g) (graphRight g) x‖≤eps) :
    let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x;
    let u := starUnitVector (graphLeft g) (graphRight g) x;
    ∃ z : EuclideanSpace ℝ (CutEdge g), ∃ ell : ℝ, ‖z‖=1 ∧ A z=ell•z ∧
      1-eps ≤ ell ∧ ell ≤ 1+eps ∧ 1-2*eps ≤ (inner ℝ u z:ℝ)^2 ∧
      ‖A-ell•averageProjection z‖≤eps := by
  let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
  let u := starUnitVector (graphLeft g) (graphRight g) x
  have hu := starUnitVector_norm (graphLeft g) (graphRight g) x
    (fun e he => hn e (congrArg Subtype.val he)) (graphDegree_pos g x)
  refine exact_mode_of_close_rank_one A (physical_link_symmetric g os hw D x) u hu he he' ?_
  rw [starUnitVector_projection _ _ _ (graphDegree_pos g x)]
  exact hC

/-- Power iteration supplies the true normalized spatial mode for the
real link. The free iteration horizon is separate from the path length. -/
theorem physical_link_true_mode_sup (g : Graph) (os : Finset Offer)
    (hw : ∀ a∈os,Eligible g a) (D eps H ell : ℝ) (x : GraphVertex g)
    (z : EuclideanSpace ℝ (CutEdge g))
    (hn : ∀ e : CutEdge g, e.1.1 ≠ e.1.2) (hD : 0 < D) (hH : 0 ≤ H) (hell : 0<ell)
    (hCount : ∀ e : CutEdge g, (((physicalCatalog g os hw).offers e).card:ℝ)/D ≤ H)
    (hz : ‖z‖=1)
    (hEig : localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x z=ell•z)
    (hE : ‖localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x -
      ell•averageProjection z‖≤eps)
    (hC : (inner ℝ z (starUnitVector (graphLeft g) (graphRight g) x):ℝ) ≠0)
    (k : ℕ) (i : CutEdge g) :
    |z i| ≤ (H^(k+1)*(Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹+
      eps^(k+1))/(ell^(k+1)*|(inner ℝ z (starUnitVector (graphLeft g) (graphRight g) x):ℝ)|) := by
  let u := starUnitVector (graphLeft g) (graphRight g) x
  let b := (Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹
  have hu := starUnitVector_norm (graphLeft g) (graphRight g) x
    (fun e he => hn e (congrArg Subtype.val he)) (graphDegree_pos g x)
  have hb : 0 ≤ b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine euc_link_eigenmode_sup_from_rows _ (physical_link_symmetric g os hw D x)
    u z hu hz hH hb hell hEig hE hC ?_ ?_ ?_ k i
  · intro j l
    rw [physicalLink_entry]
    split <;> positivity
  · intro j
    rw [actual_link_row_sum]
    split
    · exact hCount j
    · exact hH
  · intro j
    change |b*starMark (graphLeft g) (graphRight g) x j| ≤ b
    rw [graphStarMark]
    split <;> simp [abs_of_nonneg hb,hb]

end JSP960.BookPrivateCavity

