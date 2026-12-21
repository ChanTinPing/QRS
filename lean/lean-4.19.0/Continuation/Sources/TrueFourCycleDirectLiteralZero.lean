module

public import TrueFourCycleDirectLiteralSeed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem direct_nuisance_zero_if_unoffered (n : ℕ) (V : Finset ℕ) (T : Offer)
    (e : Edge) (s : ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hz : T∉suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h)) :
    nativeDirectNuisanceDiff n V T e s h=0 := by
  classical
  unfold nativeDirectNuisanceDiff
  let os := nativeNonincidentMask (suffixCatalog (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) h)) V T
  have hT : T∉os :=
    fun hT=>hz ((native_nonincident_mask_mem _ _ _ _).mp hT).1
  have hEq : os.filter (fun U=>decide (U≠T))=os := by
    apply List.filter_eq_self.mpr
    intro U hu
    exact decide_eq_true (fun he=>hT (he ▸ hu))
  dsimp only
  change ((PriorityClockLaw.clockMeasure clockMeasure)
    {x : JSP960.BookSingleSurvival.Catalog.OfferType os→ℝ | differsOn e
      (scan _ (openedOrder (os.filter fun U=>decide (U≠T)) (forwardNamedPrio x) s)).1
      (scan _ (openedOrder os (forwardNamedPrio x) s)).1}).toReal=0
  rw [hEq]
  simp [differsOn]

theorem direct_actual_charge_zero_without_face (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) (p b : ℝ)
    (hf : ¬directActualHasFace n v h) :
    directActualFiniteCharge n v h p b=0 := by
  classical
  let full := suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h)
  have hNot (T : Offer) (hV : faceVerts T⊆directNamedRoots v) : T∉full :=
    fun ht=>hf ⟨T,ht,hV⟩
  have hParts (j : Fin 4) : directPairPay n v j h=0 ∧ directBackgroundPay n v j h=0 := by
    let Q := directChosenFaces v j
    have hV := direct_rotated_roots v j
    have hu : faceVerts Q.ac⊆directNamedRoots v := by rw [hV,Q.ac_verts]; intro u hu; simp at hu ⊢; tauto
    have hw : faceVerts Q.bd⊆directNamedRoots v := by rw [hV,Q.bd_verts]; intro u hu; simp at hu ⊢; tauto
    have ha : faceVerts Q.nA⊆directNamedRoots v := by rw [hV,Q.nA_verts]; intro u hu; simp at hu ⊢; tauto
    have hb : faceVerts Q.nB⊆directNamedRoots v := by rw [hV,Q.nB_verts]; intro u hu; simp at hu ⊢; tauto
    have hU : Q.ac∉full.toFinset := by simpa using hNot _ hu
    have hW : Q.bd∉full.toFinset := by simpa using hNot _ hw
    constructor
    · change directEnabledResidual (full.toFinset.erase Q.bd) Q.ac _ _ 1+
        directEnabledResidual (full.toFinset.erase Q.ac) Q.bd _ _ 1=0
      simp [directEnabledResidual,Finset.mem_erase,hU,hW]
    · change nativeDirectNuisanceDiff n (directNamedRoots v) Q.nA _ _ h+
        nativeDirectNuisanceDiff n (directNamedRoots v) Q.nB _ _ h=0
      rw [direct_nuisance_zero_if_unoffered _ _ _ _ _ _ (hNot _ ha),
        direct_nuisance_zero_if_unoffered _ _ _ _ _ _ (hNot _ hb),add_zero]
  unfold directActualFiniteCharge
  simp [hf,fun j=>(hParts j).1,fun j=>(hParts j).2]

theorem direct_literal_finite_charge_nonneg (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) (p b : ℝ) (hp : 0≤p) (hb : 0≤b) :
    0≤directActualFiniteCharge n v h p b := by
  classical
  have hd (j : Fin 4) : 0≤directPairPay n v j h :=
    add_nonneg (direct_enabled_residual_nonneg _ _ _ _ _) (direct_enabled_residual_nonneg _ _ _ _ _)
  have hn (j : Fin 4) : 0≤directBackgroundPay n v j h :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hC (j : Fin 4) : 0≤directPositiveClip n v j h := le_max_left _ _
  unfold directActualFiniteCharge
  dsimp only
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j _
    split
    · exact add_nonneg (hd j) (hn j)
    · exact le_rfl
  · split
    · apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro j _
      split
      · linarith [hC j,hn j]
      · exact le_rfl
    · exact le_rfl

end
end JSP960.TrueFourCycle
