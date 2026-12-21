module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeInitialChartPaidViaCalibration
public import TrueFourCycleNativeLateCheckedMixedVolume
@[expose] public section

/-! Tag-local pointwise payment. Unused extra support edges need no singleton estimate.

Pointwise payment for the new part of an actual stopped
chart: two singleton side rows are paid at each *one* named
clock, while an ordinary outside gate pays its paired row at
its own clock. This is the input to the mixed cell kernel,
not a statement that the old stopping event is independent. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J K : Type*} [Fintype J] [Fintype K]
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _

set_option maxHeartbeats 4600000 in
theorem mixed_actual_new_named_and_private_gate_mass_product_at_tags
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (tag : J×Bool→HostEdge g) (e : HostEdge g)
    (a : K→Address Unit g (trimOffers os ban) B)
    (hA : ∀ k,a k∈catalog (a k).1 ∧ supportedFocus (a k).1)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hQ : q≤B) (hK : ∀ k,(nextCall (a k)).history.back.length+q≤B)
    (D : ℝ) (hD : 1024≤D)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (j : J) (b : Bool) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) (tag (j,b)) {tag (j,b)})
        (q+1) s).toReal≤2*benchmark D s)
    (t : J⊕K→ℝ) (ht : ∀ j,t j∈Icc (0:ℝ) 1) :
    let c := initialFreshRows ban tag e a
    let src : ((J×Bool)⊕K)→J⊕K := Sum.elim (fun z=>.inl z.1) Sum.inr
    let row := fun j=>retainedSideCatalog {ter (c j).root} (c j)
    (∏ j,∏ z∈(row j).toFinset,failMass z q (t (src j))) ≤
      (16:ℝ≥0∞)^Fintype.card (J⊕K)*∏ j,weightENN D (t j) := by
  classical
  intro c src row
  have hRoom (i : (J×Bool)⊕K) : (c i).history.back.length+q≤B := by
    cases i with
    | inl j => simpa [c,initialFreshRows,rootCall,History.empty] using hQ
    | inr j => exact hK j
  have hNamed (j : J) (b : Bool) :
      firstRowPassMass (c (.inl (j,b))) (row (.inl (j,b))) q (t (.inl j))≤
        ENNReal.ofReal (4*benchmark D (t (.inl j))) := by
    let u := tag (j,b)
    have hu : supportedFocus (rootCall (os:=trimOffers os ban) (L:=B) u {u}) := by
      change ({u}:Finset (HostEdge g)).card≤1
      simp
    exact actual_initial_named_retained_row_bound hw _ hu q (hRoom (.inl (j,b)))
      (ter u) _ D hD (ht _) (hS j b _ (ht _)) (hC q (by simp))
  have hPaired (j : K) :
      firstRowPassMass (c (.inr j)) (row (.inr j)) q (t (.inr j))≤8*weightENN D (t (.inr j)) := by
    let z := attachAddressTag e (a j)
    have hZ : z∈catalog z.1 := by
      change z∈catalog (attachCallTag e (a j).1)
      rw [attach_tag_catalog]
      exact List.mem_map.mpr ⟨a j,(hA j).1,rfl⟩
    exact actual_initial_private_retained_row_bound hw z hZ (hA j).2 q
      (hRoom (.inr j)) (ter e) _ D hD (ht _) hC
  have hRows (j : (J×Bool)⊕K) :
      (∏ z∈(row j).toFinset,failMass z q (t (src j)))=
        firstRowPassMass (c j) (row j) q (t (src j)) := by
    exact (first_row_pass_mass_exact (c j) (row j) (retainedSideCatalog_subset _ _) q (hRoom j) _).symm
  simp only [hRows]
  rw [Fintype.prod_sum_type]
  rw [Fintype.prod_prod_type]
  have hSq (j : J) :
      (∏ b : Bool,firstRowPassMass (c (.inl (j,b))) (row (.inl (j,b))) q (t (src (.inl (j,b)))))≤
        16*weightENN D (t (.inl j)) := by
    refine (Finset.prod_le_prod' (fun b _=>hNamed j b)).trans_eq ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_bool]
    have h0 : 0≤benchmark D (t (.inl j)) :=
      (benchmark_pos (by linarith : (0:ℝ)≤D) (ht (.inl j)).1).le
    rw [←ENNReal.ofReal_pow (mul_nonneg (by norm_num) h0),mul_pow,
      benchmark_sq (by linarith : (0:ℝ)≤D) (ht (.inl j)).1]
    norm_num [weightENN,BookSingleSurvival.OffPathEnvelope.weight,ENNReal.ofReal_mul]
  have hP' (j : K) : firstRowPassMass (c (.inr j)) (row (.inr j)) q (t (src (.inr j)))≤
      16*weightENN D (t (.inr j)) :=
    (hPaired j).trans (mul_le_mul_right' (by norm_num : (8:ℝ≥0∞)≤16) _)
  have hBounds := mul_le_mul' (Finset.prod_le_prod' (s:=Finset.univ) (fun j _=>hSq j))
    (Finset.prod_le_prod' (s:=Finset.univ) (fun j _=>hP' j))
  refine hBounds.trans_eq ?_
  rw [Fintype.prod_sum_type,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.prod_const,Finset.card_univ,Finset.card_univ,Fintype.card_sum,pow_add]
  ac_rfl

end
end JSP960.TrueFourCycle
