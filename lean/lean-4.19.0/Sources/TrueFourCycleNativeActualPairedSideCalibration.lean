module

public import TrueFourCycleNativeEffectivePaidSide
public import TrueFourCycleNativeRetainedRowBudget
public import TrueFourCycleNativeRetainedParent
public import BookPrivateCavityBannedPairIntegration
@[expose] public section

/-! The ordinary parent is forbidden only at its own row. Distinct
spokes of that parent cannot belong to the same other triangle.
The paid paired row therefore factors into the exact two omitted-parent
cavities of the trimmed *ambient* graph and then pays its bounded
additional retained competitors multiplicatively. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 2400000 in
theorem physical_pair_omit_exact_at_actual_child
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call R g os B) (e f : CutEdge g) (p : CutFace os.toFinset)
    (hne : e≠f) (hFocus : c.focus={e,f}) (hPar : c.parent=some p)
    (he : e.val∈faceEdges p.val) (hf : f.val∈faceEdges p.val)
    (n : ℕ) (hCap : n=0∨c.history.back.length+(n-1)≤B)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let C := physicalCatalog g os.toFinset hw
    (callMass c n t).toReal=C.omit (C.depthHit n) e p t*C.omit (C.depthHit n) f p t := by
  classical
  intro C
  have hEff : Disjoint (hostPrivateOffers hw c e) (hostPrivateOffers hw c f) := by
    apply Finset.disjoint_left.mpr
    intro T hE hF
    have hE' : T∈(C.offers e).erase p := by simpa [hostPrivateOffers,hPar] using hE
    have hF' : T∈(C.offers f).erase p := by simpa [hostPrivateOffers,hPar] using hF
    have hh := offer_eq_of_two_edges (fun h=>hne (Subtype.ext h))
      ((mem_physicalCatalog g os.toFinset hw T e).mp (Finset.mem_erase.mp hE').2)
      ((mem_physicalCatalog g os.toFinset hw T f).mp (Finset.mem_erase.mp hF').2) he hf
    exact (Finset.mem_erase.mp hE').1 (Subtype.ext hh)
  have hD : DisjointFocus hw c := by
    intro x y hx hy hxy
    rw [hFocus] at hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hxy rfl).elim
    · exact hEff
    · exact hEff.symm
    · exact (hxy rfl).elim
  unfold callMass
  rw [physical_eager_probability_of_disjoint hw n c hD hCap t ht,
    physicalTapePass,hFocus,hPar,Finset.prod_insert (by simpa using hne),Finset.prod_singleton,
    ENNReal.toReal_mul,tape_survival_omit C n e p t ht,tape_survival_omit C n f p t ht,
    ENNReal.toReal_ofReal (bounded_finite_omit C n e p ht),
    ENNReal.toReal_ofReal (bounded_finite_omit C n f p ht)]

theorem retained_physical_paired_row_weight_upper
    {J : Type*} [Fintype J]
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call R g os B) (e f : CutEdge g) (p : CutFace os.toFinset)
    (hne : e≠f) (hFocus : c.focus={e,f}) (hPar : c.parent=some p)
    (he : e.val∈faceEdges p.val) (hf : f.val∈faceEdges p.val)
    (j : ℕ) (hCap : c.history.back.length+j≤B)
    (terminal : J→List (OfferType os)) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (w : ℝ≥0∞) (hw₁ : w≤1)
    (hW : ∀ a∈(catalog c).toFinset \ (retainedSideCatalog (range terminal) c).toFinset,
      w≤failMass a j s)
    {D β : ℝ} (hβ : 0≤β) (hD : 0≤D)
    (hCalE : (physicalCatalog g os.toFinset hw).omit
      ((physicalCatalog g os.toFinset hw).depthHit (j+1)) e p s≤β*benchmark D s)
    (hCalF : (physicalCatalog g os.toFinset hw).omit
      ((physicalCatalog g os.toFinset hw).depthHit (j+1)) f p s≤β*benchmark D s) :
    (w^(Fintype.card J)*firstRowPassMass c (retainedSideCatalog (range terminal) c) j s).toReal≤
      β^2*weight D s := by
  have h := retained_side_row_mass_with_marked_word_budget c terminal j hCap s w hw₁ hW
  have hFin : callMass c (j+1) s≠⊤ := measure_ne_top _ _
  refine (ENNReal.toReal_mono hFin h).trans ?_
  have hCap' : j+1=0∨c.history.back.length+(j+1-1)≤B := by exact Or.inr (by simpa using hCap)
  rw [physical_pair_omit_exact_at_actual_child hw c e f p hne hFocus hPar he hf (j+1) hCap' hs]
  refine (mul_le_mul hCalE hCalF (bounded_finite_omit _ _ _ _ hs)
    (mul_nonneg hβ (benchmark_pos hD hs.1).le)).trans_eq ?_
  rw [weight,←benchmark_sq hD hs.1]
  ring

end
end JSP960.TrueFourCycle

