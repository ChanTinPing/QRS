module

public import BookSingleSurvivalOffPathTiming
@[expose] public section

/-!
# Extract the selected priorities from the untouched outer tape

The projection is measure-preserving for any finite injective selection
of independent clock coordinates. Logical occurrence addresses, not
physical types, are the coordinates. In particular three disjoint
segments are not asserted independent after actual visitation.
-/
namespace JSP960.BookSingleSurvival.PathProjection
open MeasureTheory Set
open CompetitionConditioning CompetitionCones OffPathTiming
open TerminalInvariants RemovalProcess Catalog
open JSP960.BookPrivateCavity
open scoped ENNReal BigOperators
universe u v
noncomputable section

section Projection
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] {A : Type*} [MeasurableSpace A]

theorem clock_subselection_preserves (μ : Measure A) [IsProbabilityMeasure μ]
    (f : J → I) (hf : Function.Injective f) :
    MeasurePreserving (fun x : I → A => fun j => x (f j))
      (Measure.pi (fun _ : I => μ)) (Measure.pi (fun _ : J => μ)) := by
  classical
  let project := fun x : I → A => fun j => x (f j)
  have hM : Measurable project := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  refine ⟨hM,(Measure.pi_eq fun S hS => ?_).symm⟩
  let U (i : I) := if h : ∃ j, f j = i then S (Classical.choose h) else univ
  have hU (j : J) : U (f j) = S j := by
    have h : ∃ k, f k = f j := ⟨j,rfl⟩
    have hEq : Classical.choose h = j := hf (Classical.choose_spec h)
    simpa only [U,dite_eq_left h] using congrArg S hEq
  have hPre : project ⁻¹' univ.pi S = univ.pi U := by
    ext x
    simp only [mem_preimage,mem_univ_pi,project]
    constructor
    · intro h i
      by_cases he : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := he
        simpa [hU] using h j
      · simp [U,he]
    · intro h j
      simpa [hU] using h (f j)
  rw [Measure.map_apply hM (MeasurableSet.pi Set.countable_univ fun i _ => hS i),
    hPre, Measure.pi_pi]
  let R : Finset I := Finset.univ.image f
  rw [← Finset.prod_subset (Finset.subset_univ R)]
  · rw [Finset.prod_image (fun _ _ _ _ h => hf h)]
    simp only [hU]
  · intro i hi hOut
    have hh : ¬∃ j, f j = i := by
      rintro ⟨j,rfl⟩
      exact hOut (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    simp [U,hh]

end Projection

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : Nat}
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Slots (a b c : ℕ) := (Fin a ⊕ Fin b) ⊕ Fin c

def threePick {a b c : ℕ} (x : Slots a b c → ℝ) : Triple a b c :=
  ((fun i => x (.inl (.inl i)), fun i => x (.inl (.inr i))), fun i => x (.inr i))

theorem threePick_preserves (a b c : ℕ) :
    MeasurePreserving (threePick (a:=a) (b:=b) (c:=c))
      (Measure.pi (fun _ : Slots a b c => clockMeasure)) (threeRaw a b c) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Slots a b c => ℝ)
  let e' := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
  have h := measurePreserving_sumPiEquivProdPi (fun _ : Slots a b c => clockMeasure)
  have hh := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => clockMeasure)
  have hi : MeasurePreserving (fun x : Fin c → ℝ => x)
      (Measure.pi (fun _ : Fin c => clockMeasure)) (Measure.pi (fun _ : Fin c => clockMeasure)) :=
    MeasurePreserving.id _
  exact (hh.prod hi).comp h

omit [DecidableEq I] in
/-- The integral over the unused tape can now be replaced by the joint
law of exactly the three lists of selected coordinates, if the bound
depends only on those. -/

theorem selected_complement_preserves (a b c : ℕ)
    (off : I → Address Root g os L)
    (wordAt : Slots a b c → Address Root g os L) (hinj : Function.Injective wordAt)
    (hOutside : ∀ j i, wordAt j ∉ Cone (off i)) :
    MeasurePreserving
      (fun outer : Other off => threePick (fun j =>
        outer ⟨wordAt j,assign_none_of_outside off (wordAt j) (hOutside j)⟩))
      (Measure.pi (fun _ : {q // assignCone off q = none} => clockMeasure))
      (threeRaw a b c) := by
  classical
  let pick : Slots a b c → {q // assignCone off q = none} :=
    fun j => ⟨wordAt j,assign_none_of_outside off (wordAt j) (hOutside j)⟩
  have hP : Function.Injective pick := fun a b h => hinj (congrArg Subtype.val h)
  exact (threePick_preserves a b c).comp (clock_subselection_preserves clockMeasure pick hP)

/-- The actual continuous private witness budget. The witness retains
only its selected clock order and its necessary hypothetical off-path
failures. The supply of disjoint cones, and the pointwise product bound,
are explicit hypotheses to be checked from the retained path template. -/
theorem actual_likelihood_bound (a b c : ℕ)
    (off : I → Address Root g os L)
    (hDis : ∀ i j, i ≠ j → Disjoint (Cone (off i)) (Cone (off j)))
    (wordAt : Slots a b c → Address Root g os L) (hinj : Function.Injective wordAt)
    (hOutside : ∀ j i, wordAt j ∉ Cone (off i))
    (fuel : I → ℕ) (hCap : ∀ i, (off i).1.history.back.length + fuel i ≤ L)
    (cut : Other off → I → ℝ) (hCut : ∀ i, Measurable fun x => cut x i)
    (G : Set (Triple a b c)) (hG : MeasurableSet G) (hOrder : G ⊆ threeOrders a b c)
    {D : ℝ} (hD : 0 < D) (K : ℝ≥0∞)
    (hBound : ∀ x : Other off,
      threePick (fun j => x ⟨wordAt j,assign_none_of_outside off (wordAt j) (hOutside j)⟩) ∈ G →
      (∏ i, (Measure.pi (fun _ : {q // assignCone off q = some i} => clockMeasure))
        (allowedCompetitor off i fuel (cut x))) ≤
      K * threeWeight D (threePick (fun j =>
        x ⟨wordAt j,assign_none_of_outside off (wordAt j) (hOutside j)⟩))) :
    (Measure.pi (fun _ : Address Root g os L => clockMeasure)) {get |
      threePick (fun j => get (wordAt j)) ∈ G ∧
      ∀ i, get (off i) < cut (other off get) i → rawFailed (off i) (fuel i) get} ≤
    K * (ENNReal.ofReal (WitnessMass.timeBudget D))^(a+b+c) *
      ((a.factorial : ℝ≥0∞)⁻¹ * (b.factorial : ℝ≥0∞)⁻¹ * (c.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let observe := fun x : Other off => threePick (fun j =>
    x ⟨wordAt j,assign_none_of_outside off (wordAt j) (hOutside j)⟩)
  let M := Measure.pi (fun _ : {q // assignCone off q = none} => clockMeasure)
  have hoc : MeasurePreserving observe M (threeRaw a b c) :=
    selected_complement_preserves a b c off wordAt hinj hOutside
  have hEm : MeasurableSet (observe ⁻¹' G) := hG.preimage hoc.measurable
  have hE : {get : Address Root g os L → ℝ |
      threePick (fun j => get (wordAt j)) ∈ G ∧
      ∀ i, get (off i) < cut (other off get) i → rawFailed (off i) (fuel i) get} =
      {get | other off get ∈ observe ⁻¹' G ∧
        ∀ i, get (off i) < cut (other off get) i → rawFailed (off i) (fuel i) get} := rfl
  rw [hE,dynamic_cutoff_factorization clockMeasure off hDis fuel hCap cut hCut (observe ⁻¹' G) hEm]
  have hm : (∫⁻ x in observe ⁻¹' G,
      ∏ i, (Measure.pi (fun _ : {q // assignCone off q = some i} => clockMeasure))
        (allowedCompetitor off i fuel (cut x)) ∂M) ≤
      ∫⁻ x in observe ⁻¹' G, K * threeWeight D (observe x) ∂M :=
    lintegral_mono_ae ((ae_restrict_mem hEm).mono fun x hx => hBound x hx)
  apply hm.trans
  have heq : (∫⁻ x in observe ⁻¹' G, K * threeWeight D (observe x) ∂M) =
      ∫⁻ x in G, K * threeWeight D x ∂threeRaw a b c := by
    rw [← lintegral_indicator hEm, ← lintegral_indicator hG]
    have hh (x : Other off) :
        (observe ⁻¹' G).indicator (fun y => K * threeWeight D (observe y)) x =
          G.indicator (fun y => K * threeWeight D y) (observe x) := by
      by_cases hm : observe x ∈ G
      · have hm' : x ∈ observe ⁻¹' G := hm
        rw [Set.indicator_of_mem hm',Set.indicator_of_mem hm]
      · have hm' : x ∉ observe ⁻¹' G := hm
        rw [Set.indicator_of_notMem hm',Set.indicator_of_notMem hm]
    exact (lintegral_congr hh).trans
      (hoc.lintegral_comp ((measurable_const.mul (threeWeight_measurable D a b c)).indicator hG))
  rw [heq]
  exact three_path_likelihood_bound hD a b c G hG hOrder _ K (fun _ _ => le_rfl)

end
end JSP960.BookSingleSurvival.PathProjection
