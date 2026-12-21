module

public import CriticalQueryReferenceVisibleStencil
public import CriticalQueryReferenceVisibleRateAtoms
public import CriticalQueryReferenceVisibleRateCompare
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

def referenceVisibleReport (bin : A→J) (W m : ℕ) (w : Fin m→Option A→Bool) :
    Option J→Option (Fin (W+2)) :=
  referenceMarkedBatch W m ((pathEquiv (Option J→Option (Fin (W+2))) m).symm
    (fun i => referenceOneSite W (referenceMarkOutcome bin (w i))))

def referenceVisibleReportLaw (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) (W m : ℕ) :
    FiniteLaw (Option J→Option (Fin (W+2))) :=
  mapLaw (piLaw (fun _ : Fin m => bitField (E:=Option A) q hp hq))
    (referenceVisibleReport bin W m)

theorem referenceVisibleReportLaw_exact (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) (W m : ℕ) :
    let a := referenceBirthColorRates bin q hp hq
    let ha := referenceBirthColorRates_nonneg bin q hp hq
    let hA := (referenceBirthColorRates_sum bin q hp hq).trans_le hq
    referenceVisibleReportLaw bin q hp hq W m =
      mapLaw (constantTape (mapLaw (referenceCategorical a ha hA) (referenceOneSite W)) m)
        (referenceMarkedBatch W m) := by
  classical
  dsimp only
  let X := Option J→Option (Fin (W+2))
  let p := bitField (E:=Option A) q hp hq
  let a := referenceBirthColorRates bin q hp hq
  let ha := referenceBirthColorRates_nonneg bin q hp hq
  let hA := (referenceBirthColorRates_sum bin q hp hq).trans_le hq
  let s := mapLaw (referenceCategorical a ha hA) (referenceOneSite W)
  let f := (referenceOneSite W)∘referenceMarkOutcome bin
  have hSite : mapLaw p f=s := by
    rw [←map_comp_law,reference_categorical_site_from_graph_atoms]
  let E := pathEquiv X m
  have hArray : mapLaw (piLaw (fun _ : Fin m => p)) (fun w i=>f (w i)) = piLaw (fun _ : Fin m => s) := by
    apply eqLaw_of_mass
    funext w
    rw [mass_piMap,hSite]
  have hTape : mapLaw (piLaw (fun _ : Fin m => s)) E.symm=constantTape s m := by
    apply eqLaw_of_mass
    funext w
    rw [mass_map_equiv,constantTape_mass_prod]
    rfl
  change mapLaw (piLaw (fun _ : Fin m => p))
    (referenceMarkedBatch W m ∘ E.symm ∘ (fun w i=>f (w i)))=_
  rw [←map_comp_law,←map_comp_law,hArray,hTape]

def referenceSlotSize (bin : A→J) (j : J) : ℝ :=
  (((univ : Finset A).filter (fun a => bin a=j)).card:ℝ)

theorem referenceBirthColorRates_exact_mark (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) (j : J) :
    referenceBirthColorRates bin q hp hq (some j) =
      referenceSlotSize bin j*q^2*(1-q)^(Fintype.card A-1) := by
  rw [referenceBirthColorRates,referenceMarkOutcome_event_mass,referenceMarked_tag_rate]
  rfl

omit [DecidableEq A] in
theorem referenceSlotSize_sum (bin : A→J) : (∑ j,referenceSlotSize bin j)=(Fintype.card A:ℝ) := by
  classical
  unfold referenceSlotSize
  rw [←Nat.cast_sum,←Finset.card_univ (α:=A)]
  exact_mod_cast Finset.card_eq_sum_card_fiberwise (s := (univ : Finset A))
    (t := (univ : Finset J)) (f := bin) (fun _ _ => mem_univ _ ) |>.symm

/-- Actual ER marked row report against the same common visible ideal
Poisson kernel as the deletion terminal graph.  The total offspring
rate is the exact number of unseen candidates times q; depletion pays
only the marked intensity discrepancy. -/
theorem reference_visible_report_to_common_ideal
    (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) (r : ℝ) (W m : ℕ) (hmr : (m:ℝ)≤r)
    (b : Option J→ℝ) (hb : ∀ i,0≤b i)
    (hbMark : ∀ j,b (some j)=r*q^2*referenceSlotSize bin j)
    (hbTot : (∑ i,b i)=(m:ℝ)*q) :
    hsq (referenceVisibleReportLaw bin q hp hq W m) (poiColors b hb W) ≤
      2*(m:ℝ)*q^2+
        4*((r-(m:ℝ))*q^2*(Fintype.card A:ℝ)+(m:ℝ)*q^3*(Fintype.card A:ℝ)^2) := by
  let a := referenceBirthColorRates bin q hp hq
  let ha := referenceBirthColorRates_nonneg bin q hp hq
  let hA := (referenceBirthColorRates_sum bin q hp hq).trans_le hq
  let a₁ := fun j => (m:ℝ)*a j
  let ha₁ := fun j => mul_nonneg (Nat.cast_nonneg m) (ha j)
  have H₁ : hsq (referenceVisibleReportLaw bin q hp hq W m) (poiColors a₁ ha₁ W)≤(m:ℝ)*q^2 := by
    rw [referenceVisibleReportLaw_exact]
    have H := referenceCategorical_batch_hsq a ha hA W m
    rwa [referenceBirthColorRates_sum] at H
  have hR (j : J) : a₁ (some j)=(m:ℝ)*q^2*(1-q)^(Fintype.card A-1)*referenceSlotSize bin j := by
    unfold a₁ a
    rw [referenceBirthColorRates_exact_mark]
    ring
  have hTot : (∑ i,a₁ i)=(∑ i,b i) := by
    unfold a₁ a
    rw [←mul_sum,referenceBirthColorRates_sum,hbTot]
  have H₂ := reference_mark_poisson_ideal_rate_compare a₁ b ha₁ hb
    (referenceSlotSize bin) (fun _ => Nat.cast_nonneg _) r m q (Fintype.card A) W
    (Nat.cast_nonneg _) hmr hp hq (referenceSlotSize_sum bin).le hR hbMark hTot
  exact (hsq_triangle_sq _ (poiColors a₁ ha₁ W) _).trans (by linarith)

end
end JSP960.CriticalQuery.Reference
