module

-- Source only. The extra zero-order face does not acquire a missing closing edge.
public import TrueFourCycleAdjacentOpenNativeAnchorErrorSplice
public import TrueFourCycleAdjacentOpenRetainedInteriorPhase
public import TrueFourCycleAdjacentOpenAbsentInteriorTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set Matrix
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem adjacent_open_native_missing_face_order_zero
    (g : Graph) (u : GraphVertex g) (D H : ℝ) (θ : CutEdge g→ℝ→ℝ)
    (F : ℝ→EffectiveEucEnd (effectivePhysicalSpoke g u))
    (a b : effectivePhysicalSpoke g u) (h : adjacentOpenPhysicalMissingPair g u a b) :
    effectiveEntryIntegral (volume.restrict (Icc (0:ℝ) H))
      (fun s=>effectiveOperatorMatrix (orderedLinkDyson false s F (fun _=>1) 0 H) *
        (Real.exp s • effectiveNativeRimMatrix g u D θ s) *
        (effectiveOperatorMatrix (orderedLinkDyson false s F (fun _=>1) 0 H))ᵀ) a b=0 := by
  let I := effectivePhysicalSpoke g u
  have hOne : effectiveOperatorMatrix (1 : EffectiveEucEnd I)=1 := by
    rw [←map_one (effectiveMatrixCLM (I:=I)),effective_operator_matrix_clm]
  have hLink : effectivePhysicalLink g u D a b=0 := by
    unfold effectivePhysicalLink
    exact ite_eq_right (fun hArg=>h.2 hArg.2)
  unfold effectiveEntryIntegral
  simp only [orderedLinkDyson,hOne,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,
    Matrix.smul_apply,effectiveNativeRimMatrix,hLink,zero_mul,smul_zero,integral_zero]

/-- A native short cone has L≥2. The whole signed matrix head is
indexed by its actual central count plus the two arm lengths. At a
missing pair only, the excluded face term with zero-length arms is
identically zero. No deletion from the occupied-pair matrix is implied. -/
theorem adjacent_open_short_interior_index_same_missing
    {A : Type*} [AddCommMonoid A] (K : ℕ) (M₀ M₁ : ℕ×ℕ→A)
    (hZero : M₁ (0,0)=0) :
    let S := (range (K+1)).filter (fun L=>2≤L)
    let T (d : ℕ) := (effectiveProxyTotalLengthPairs K d).filter (fun p=>p.1+p.2+d∈S)
    (∑ p∈T 2,M₀ p)+(∑ p∈T 1,M₁ p)=
      (∑ p∈effectiveProxyTotalLengthPairs K 2,M₀ p)+
      (∑ p∈effectiveProxyTotalLengthPairs K 1,M₁ p) := by
  intro S T
  have hMem {d : ℕ} {p : ℕ×ℕ} (hp : p∈effectiveProxyTotalLengthPairs K d) :
      p.1+p.2+d≤K := by
    exact (mem_filter.mp hp).2
  have hEq : T 2=effectiveProxyTotalLengthPairs K 2 := by
    ext p
    constructor
    · exact fun hp=>(mem_filter.mp hp).1
    · intro hp
      refine mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_range.mpr ?_,by omega⟩⟩
      have := hMem hp
      omega
  rw [hEq]
  congr 1
  unfold T
  apply sum_subset (filter_subset _ _)
  intro p hp hno
  have hUpper := hMem hp
  have hLower : ¬2≤p.1+p.2+1 := by
    intro hl
    exact hno (mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩⟩)
  have h₁ : p.1=0 := by omega
  have h₂ : p.2=0 := by omega
  have hP : p=(0,0) := Prod.ext h₁ h₂
  rw [hP,hZero]

#print axioms adjacent_open_native_missing_face_order_zero
#print axioms adjacent_open_short_interior_index_same_missing
end
end JSP960.TrueFourCycle
