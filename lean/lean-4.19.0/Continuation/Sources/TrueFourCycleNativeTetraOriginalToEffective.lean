module

public import TrueFourCycleNativeTetraOldEnrollment
public import TrueFourCycleNativeTetraPackedComparison
public import TrueFourCycleNativeOwnedIntegralTools
public import TrueFourCycleNativeOwnedPartitionIntegral
@[expose] public section

/-! One true tetra owner already chosen on the original six sweeps.
The comparison pays exactly its exterior and a six-bank raw
complement, then evaluates the shared effective winner model.
No pure independent-passive reduction is made for the tetrahedron. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m dOrd : ℕ}

set_option maxHeartbeats 26000000 in
theorem actual_original_tetra_owned_cell_to_packed_effective [Fintype Root]
    (T₀ : Offer) (hDisabled : T₀∉os) (z : ℕ) (hz : z∉faceVerts T₀)
    (hi : ∀ U∈os,Eligible g U) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hInd : within (insert z (faceVerts T₀)) g.toFinset=tetraNamedSeed (insert z (faceVerts T₀)))
    (R : NativeDisabledTetraRoles g os (tetraNamedBan (tetraNamedSeed (insert z (faceVerts T₀))) os))
    (j : Equiv.Perm (Fin 3)) (tag : Fin 3→Root)
    (hRoot : ∀ i,(R.ports (.inl (j i))).val∈faceEdges T₀)
    (t : Fin 3→ℝ) (ht : ∀ i,t i≤1) (d q : ℕ) (hDepth : d+4≤q) (hB : 0<B) (hq : q≤B)
    (phys : OfferType os≃Fin m)
    (ord : EffectiveScopedBase g os B (tetraNamedBan (tetraNamedSeed (insert z (faceVerts T₀))) os)≃Fin dOrd) :
    let S := insert z (faceVerts T₀)
    let seed := tetraNamedSeed S
    let ban := tetraNamedBan seed os
    let r (i : Fin 3) := rootCall (os:=os) (L:=B) (tag i) {R.ports (.inl (j i))}
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let P : Measure (EffectiveScopedBase g os B ban→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let D : Measure TetraGreedyTape := (Measure.pi (fun _ : Fin 3=>clockMeasure)).prod
      (Measure.pi fun e : TetraPortKey=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (R.ports e))
    |(1/2:ℝ)*(∑ p : OfferType os,∫ x,nativeOwnedCellRawScore hi T₀ (R.ports (.inl (j 0))).val
      (.tetra z) phys p q r t x ∂ν)-tetraPackedActivePassive D j t|≤
      (1/2:ℝ)*(∑ u : EffectiveScopedBase g os B ban,
        (W (effectiveCoreExteriorEvent hi seed S ban phys ord q r t u)).toReal)+
       4*(P (nativeTetraEffectiveDepthBad (B:=B) R (d+1))).toReal := by
  classical
  intro S seed ban r ν W P D
  let A := actualPresentation Root g os B hi
  let own (Z : CatalogTape Root g os B) := S⊆advance A (faceVerts T₀) Z
  let a (i : Fin 3) := R.ports (.inl (j i))
  have hA : Function.Injective a := fun _ _ h=>j.injective (Sum.inl.inj (R.ports.injective h))
  have hSeed : faceEdges T₀⊆seed :=
    (triangle_edges_subset_tetra_iff_vertices T₀ S).mpr (Finset.subset_insert _ _)
  have hBanned (T : Offer) (hT : T∈os) : T∈ban↔faceEdges T⊆seed := mem_tetraNamedBan hT
  have hFoc (i : Fin 3) : (physicalCall (r i)).focus⊆seed := by
    change physicalFocus ({a i}:Finset (HostEdge g))⊆seed
    have hUse : (a i).val∈seed := hSeed (hRoot i)
    simp [physicalFocus,hUse]
  have hStart (i : Fin 3) : (r i).history.back=[] ∧ (r i).parent=none := ⟨rfl,rfl⟩
  have hSup (i : Fin 3) : supportedFocus (r i) := by
    change ({a i}:Finset (HostEdge g)).card≤1
    simp
  have hCell (p : OfferType os) (x : RealKeys os Bool→ℝ) :
      nativeOwnedCellRawScore hi T₀ (a 0).val (.tetra z) phys p q r t x=
        originalOwnedRawCore hi seed S ban phys p q r t own x := by
    have hV : (OwnedMarkedCore.tetra z).valid T₀ g (a 0).val := ⟨hz,hInd⟩
    unfold nativeOwnedCellRawScore
    dsimp only
    rw [ite_eq_left hV]
    simp only [OwnedMarkedCore.support]
    let seed₀ := within S g.toFinset
    let ban₀ := os.toFinset.filter (fun U=>faceEdges U⊆seed₀)
    let score (F : Finset Edge) (Z : Finset Offer) :=
      originalOwnedRawCore hi F S Z phys p q r t own x
    have hBanEq : ban₀=ban := by
      ext U
      simp only [ban₀,ban,tetraNamedBan,Finset.mem_filter,seed₀,seed,S,hInd]
    change score seed₀ ban₀=score seed ban
    calc
      _ = score seed ban₀ := congrArg (fun F=>score F ban₀) hInd
      _ = _ := congrArg (fun Z=>score seed Z) hBanEq
  have hC (p : OfferType os) :
      (∫ x,nativeOwnedCellRawScore hi T₀ (a 0).val (.tetra z) phys p q r t x ∂ν)=
        ∫ x,declaredPhysicalCoreClean hi seed S ban phys p q r t x ∂ν := by
    simp_rw [hCell]
    exact actual_direct_owned_raw_integral_eq_clean hi seed S ban hCanon hInd hBanned
      phys ord p q hB hq r t hFoc hStart hSup own
      (fun x u hRaw hClean hRead hNon=>
        actual_clean_nonzero_tetra_owner_enrolls_old T₀ hDisabled z hi ban hCanon hInd hBanned
          r t a tag hA (fun _=>rfl) hRoot hB hq phys ord p x u hClean hRead hRaw hNon)
  have hExt := declared_core_signed_sum_error_le_exact_exterior_mass hi
    seed S ban hCanon hInd hBanned phys ord q hB hq r t hFoc hStart hSup
  have hPacked := actual_tetra_effective_pivots_full_packed_bound R hi j d q hDepth tag t ht phys ord
  have hSum :
      (∑ p : OfferType os,∫ x,nativeOwnedCellRawScore hi T₀ (R.ports (.inl (j 0))).val
        (.tetra z) phys p q r t x ∂ν)=
        ∑ p : OfferType os,∫ x,declaredPhysicalCoreClean hi seed S ban phys p q r t x ∂ν :=
    Finset.sum_congr rfl (fun p _=>hC p)
  rw [hSum]
  let X := ∑ p : OfferType os,∫ x,declaredPhysicalCoreClean hi seed S ban phys p q r t x ∂ν
  let Y := ∑ u : EffectiveScopedBase g os B ban,∫ x,declaredEffectiveCoreBrace ban phys ord q r t u x ∂W
  calc
    |(1/2:ℝ)*X-tetraPackedActivePassive D j t|≤
        |(1/2:ℝ)*(X-Y)|+|(1/2:ℝ)*Y-tetraPackedActivePassive D j t| := by
      convert abs_add_le ((1/2:ℝ)*(X-Y)) ((1/2:ℝ)*Y-tetraPackedActivePassive D j t) using 2
      ring
    _≤_ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left hExt (by norm_num)) hPacked

end
end JSP960.TrueFourCycle
