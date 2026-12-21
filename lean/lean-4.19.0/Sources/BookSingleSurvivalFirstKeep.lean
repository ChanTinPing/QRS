module

public import BookSingleSurvivalSiteReady
public import BookSingleSurvivalConcreteBlocks
@[expose] public section

/-! # First-level retention uses the same physical cavity bound -/
namespace JSP960.BookSingleSurvival.FirstKeep

open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity
open Catalog Replay Eager OffPathTiming BlockAssembly ConcreteBlocks
open CompetitionConditioning PreparedCalibration
open scoped ENNReal BigOperators

universe u
noncomputable section

variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

abbrev law (i : Owner Root os) : Measure (TapeAt (g:=g) (L:=L) i) :=
  Measure.pi (fun _ => clockMeasure)

private theorem pi_coordinate_mass {J : Type*} [Fintype J] {V : J → Type*}
    [∀ j : J, MeasurableSpace (V j)] (μ : ∀ j, Measure (V j))
    [∀ j : J, IsProbabilityMeasure (μ j)] (i : J) (B : Set (V i)) :
    (Measure.pi μ) {x | x i ∈ B} = μ i B := by
  classical
  let K (j : J) : Set (V j) := if h : j = i then {y | h ▸ y ∈ B} else univ
  have hEq : {x : ∀ j, V j | x i ∈ B} = Set.univ.pi K := by
    ext x
    rw [Set.mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j
        simpa [K] using hx
      · simp [K,hj]
    · intro h
      simpa [K] using h i
  rw [hEq,Measure.pi_pi,Finset.prod_eq_single i]
  · simp [K]
  · intro j _ hj
    simp [K,hj]
  · simp

/-- The first-level grouped tape pays exactly the original candidate's
failure mass. Inactive owners never incur a conditioning cost. -/
theorem failureAt_mass (r : Root) (focus : Finset (HostEdge g))
    (a : OfferType os) (fuel : Nat) (hf : fuel ≤ L) (t : ℝ) :
    let o : Address Root g os L := (rootCall r focus,a)
    law (g:=g) (L:=L) (r,some a) (failureAt o fuel t) = failMass o fuel t := by
  classical
  let o : Address Root g os L := (rootCall r focus,a)
  let A : Set (Address Root g os L → ℝ) := {get | get o < t → rawFailed o fuel get}
  change law (g:=g) (L:=L) (r,some a) _ =
    (Measure.pi (fun _ : Address Root g os L => clockMeasure)) A
  have hA : MeasurableSet A := by
    have hAeq : A = {get : Address Root g os L → ℝ | get o < t}ᶜ ∪
      {get : Address Root g os L → ℝ | rawFailed o fuel get} := by
      ext get
      simp only [A,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
      tauto
    rw [hAeq]
    exact (measurableSet_lt (measurable_pi_apply o) measurable_const).compl.union
      (rawFailed_measurable o fuel id (fun a => measurable_pi_apply a))
  rw [← (flatten_preserves clockMeasure (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L))).measure_preimage hA.nullMeasurableSet]
  change _ = (Measure.pi (fun i : Owner Root os => law (g:=g) (L:=L) i)) (_ ⁻¹' A)
  have he : flatten (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L)) ⁻¹' A =
      {x | x (r,some a) ∈ failureAt o fuel t} := by
    ext x
    exact
      (failureAt_eval r focus a fuel hf t x).symm
  rw [he]
  exact (pi_coordinate_mass (fun i : Owner Root os => law (g:=g) (L:=L) i)
    (r,some a) (failureAt o fuel t)).symm

omit [Fintype Root] [DecidableEq Root] in
theorem root_supported (r : Root) (f : Finset (HostEdge g)) (hf : f.card ≤ 1) :
    supportedFocus (rootCall (os:=os) (L:=L) r f) := hf

/-- Every retention probability in the genuine all-spokes positive
rectangle is ≥3/4. This includes all retained witness owners at once,
so there is no need to inspect which two blocks the witness has chosen. -/
theorem all_blocks_retained
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (tags : List Root) (focus : Root → Finset (HostEdge g))
    (hfoc : ∀ r ∈ tags, (focus r).card ≤ 1)
    (fuel : Nat) (hf : fuel ≤ L)
    (C : BookPrivateCavity.Catalog (E := CutEdge g) (T := CutFace os.toFinset))
    (hC : C = physicalCatalog g os.toFinset hw)
    (M : C(ClockWindow, (CutEdge g × CutFace os.toFinset) → ℝ))
    (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {D α B : ℝ} (hD : 0 < D) (hB₀ : 0 ≤ B)
    (hB : ∀ e, (C.offers e).card ≤ B)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (hdepth : α + depthEnvelope B (fuel+1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ Icc 0 1) (i : Owner Root os) :
    ENNReal.ofReal ((3:ℝ)/4) ≤ law (g:=g) (L:=L) i (blockKeep tags focus fuel t i) := by
  classical
  obtain ⟨r,tip⟩ := i
  cases tip with
  | none => simp [blockKeep]; norm_num
  | some a =>
    let c : Call Root g os L := rootCall r (focus r)
    let X : Set (TapeAt (g:=g) (L:=L) (r,some a)) := failureAt (c,a) fuel t
    change ENNReal.ofReal ((3:ℝ)/4) ≤ law (g:=g) (L:=L) (r,some a)
      (if r ∈ tags ∧ (c,a) ∈ Catalog.catalog c then X else univ)
    by_cases hr : r ∈ tags ∧ (c,a) ∈ Catalog.catalog c
    · rw [ite_eq_left hr]
      have hm := failureAt_mass r (focus r) a fuel hf t
      change law (g:=g) (L:=L) (r,some a) X = _ at hm
      rw [hm]
      obtain ⟨e,he,ha⟩ := (candidate_exact_union hw c a).mp hr.2
      have hs := root_supported (L:=L) (os:=os) r (focus r) (hfoc r hr.1)
      apply (ENNReal.ofReal_le_ofReal (physical_fail_calibrated hw c e a hs he ha fuel
        (by simpa [c,rootCall,History.empty] using hf) C hC M hM hV hD hB₀ hB
        hwin hdepth ht)).trans
      exact ENNReal.ofReal_toReal_le
    · rw [ite_eq_right hr]; simp; norm_num

end
end JSP960.BookSingleSurvival.FirstKeep

