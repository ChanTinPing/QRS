module

public import BookSingleSurvivalCompetitionCones
@[expose] public section

/-!
# Disintegrate the private side-test product over fixed path clocks

The outer parameter can contain independently exposed selected path
clocks, or a larger complement product. The local block weights are
evaluated at the same outer parameter. This avoids an invalid
unconditional-independence claim for dynamic cutoffs.
-/
namespace JSP960.BookSingleSurvival.CompetitionConditioning
open MeasureTheory
open scoped BigOperators ENNReal
universe u v
noncomputable section

variable {I : Type u} {X : Option I → Type v}
variable [∀ i, MeasurableSpace (X i)]

def glue (p : X none × (∀ i, X (some i))) : ∀ i, X i
  | none => p.1
  | some i => p.2 i

def split (x : ∀ i, X i) : X none × (∀ i, X (some i)) :=
  (x none,fun i => x (some i))

theorem glue_measurable : Measurable (glue (X:=X)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem split_measurable : Measurable (split (X:=X)) :=
  (measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

omit [∀ i, MeasurableSpace (X i)] in
theorem split_glue (p : X none × (∀ i, X (some i))) : split (glue p) = p := rfl

omit [∀ i, MeasurableSpace (X i)] in
theorem glue_split (p : ∀ i, X i) : glue (split p) = p := by
  funext i
  cases i <;> rfl

variable [Fintype I]

theorem glue_preserves (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving glue
      ((μ none).prod (Measure.pi (fun i => μ (some i)))) (Measure.pi μ) := by
  refine ⟨glue_measurable,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply glue_measurable
    (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  have hEq : glue ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi (fun i => s (some i)) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      exact ⟨h none,fun i => h (some i)⟩
    · intro h i
      cases i with
      | none => exact h.1
      | some j => exact h.2 j
  rw [hEq,Measure.prod_prod,Measure.pi_pi,Fintype.prod_option]

/-- An exact relative-likelihood identity, not a conditional probability
at a zero-probability point. The G event can impose any joint order
condition on the selected continuous clocks. -/
theorem option_pi_dynamic_keep
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (G : Set (X none)) (hG : MeasurableSet G)
    (K : ∀ i, Set (X none × X (some i))) (hK : ∀ i, MeasurableSet (K i)) :
    (Measure.pi μ) {x | x none ∈ G ∧ ∀ i, (x none,x (some i)) ∈ K i} =
      ∫⁻ p in G, (∏ i, (μ (some i)) (Prod.mk p ⁻¹' K i)) ∂(μ none) := by
  classical
  let E : Set (∀ i, X i) := {x | x none ∈ G ∧ ∀ i, (x none,x (some i)) ∈ K i}
  have hE : MeasurableSet E := by
    have hEq : E = (fun x : ∀ i, X i => x none) ⁻¹' G ∩
        ⋂ i, (fun x : ∀ i, X i => (x none,x (some i))) ⁻¹' K i := by
      ext x
      simp [E]
    rw [hEq]
    exact (hG.preimage (measurable_pi_apply _)).inter
      (MeasurableSet.iInter fun i => (hK i).preimage
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  change (Measure.pi μ) E = _
  rw [← (glue_preserves μ).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage glue_measurable)]
  rw [← lintegral_indicator hG]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ G
  · rw [Set.indicator_of_mem hx]
    have hSlice : Prod.mk x ⁻¹' (glue ⁻¹' E) =
        Set.univ.pi (fun i => Prod.mk x ⁻¹' K i) := by
      ext y
      simp [E,hx,glue]
    rw [hSlice,Measure.pi_pi]
  · have hSlice : Prod.mk x ⁻¹' (glue ⁻¹' E) = ∅ := by
      ext y
      simp [E,hx,glue]
    simp [hSlice,hx]

section Concrete
open TerminalInvariants RemovalProcess Catalog Eager Replay
open CompetitionCones BlockAssembly ConcreteBlocks
universe w

variable {Root : Type w} [Fintype Root] {g : Graph} {os : List Offer} {L : Nat}
variable [DecidableEq I]

abbrev Other (a : I → Address Root g os L) := BlockTape (assignCone a) none

def other (a : I → Address Root g os L) (get : Address Root g os L → ℝ) : Other a :=
  fun q => get q.1

omit [Fintype Root] [DecidableEq I] in
theorem other_measurable (a : I → Address Root g os L) :
    Measurable (other a) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _

omit [Fintype Root] [DecidableEq I] in
/-- When a selected path address lies outside every competing cone, its
original clock is one of the fresh coordinates in the outer parameter. -/
theorem assign_none_of_outside (a : I → Address Root g os L) (q : Address Root g os L)
    (hq : ∀ i, q ∉ Cone (a i)) : assignCone a q = none := by
  classical
  have hh : ¬∃ i, q ∈ Cone (a i) := by rintro ⟨i,hi⟩; exact hq i hi
  simp [assignCone,hh]

omit [Fintype Root] in
private theorem cone_fill_flatten (a : I → Address Root g os L)
    (hide : ∀ i j, i ≠ j → Disjoint (Cone (a i)) (Cone (a j)))
    (x : ∀ i, BlockTape (assignCone a) i) (i : I) (q : Address Root g os L)
    (hq : q ∈ Cone (a i)) : fillCone a i (x (some i)) q = flatten (assignCone a) x q := by
  have he := assignCone_of_mem a hide i q hq
  unfold fillCone flatten
  simp only [dite_eq_left he]
  let left : {j : Option I // assignCone a q = j} := ⟨some i,he⟩
  let right : {j : Option I // assignCone a q = j} := ⟨assignCone a q,rfl⟩
  exact congrArg (fun j : {j : Option I // assignCone a q = j} =>
    x j.1 ⟨q,j.2⟩) (show left = right from Subtype.ext he.symm)

def rawFailed (o : Address Root g os L) (fuel : Nat)
    (get : Address Root g os L → ℝ) : Prop :=
  ((callScan (nextCall o) fuel (get o)).run get).2 = false

theorem rawFailed_measurable {Y : Type*} [MeasurableSpace Y]
    (o : Address Root g os L) (fuel : Nat) (get : Y → Address Root g os L → ℝ)
    (h : ∀ q, Measurable (fun x => get x q)) :
    MeasurableSet {x | rawFailed o fuel (get x)} :=
  dynamic_scanner_event_measurable (fun q => catalog (nextCall q)) fuel
    (catalog (nextCall o)) o get h (fun p => p.2 = false)

/-- For actual concrete private branches the weighted likelihood is
obtained by integrating their product over the untouched tape outer
parameter. The selected-priority chamber can be included in G. -/
theorem dynamic_cutoff_factorization (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : I → Address Root g os L)
    (hide : ∀ i j, i ≠ j → Disjoint (Cone (a i)) (Cone (a j)))
    (fuel : I → Nat) (hCap : ∀ i, (a i).1.history.back.length + fuel i ≤ L)
    (cut : Other a → I → ℝ) (hCut : ∀ i, Measurable fun x => cut x i)
    (G : Set (Other a)) (hG : MeasurableSet G) :
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | other a get ∈ G ∧ ∀ i,
        get (a i) < cut (other a get) i → rawFailed (a i) (fuel i) get} =
    ∫⁻ x in G, (∏ i, (Measure.pi (fun _ : {q // assignCone a q = some i} => μ))
      (allowedCompetitor a i fuel (cut x))) ∂(Measure.pi (fun _ : {q // assignCone a q = none} => μ)) := by
  classical
  let B := BlockTape (assignCone a)
  let M : ∀ i, Measure (B i) := fun i => Measure.pi (fun _ : {q // assignCone a q = i} => μ)
  let K (i : I) : Set (B none × B (some i)) :=
    {z | fillCone a i z.2 (a i) < cut z.1 i → rawFailed (a i) (fuel i) (fillCone a i z.2)}
  have hK (i : I) : MeasurableSet (K i) := by
    have hh1 : MeasurableSet {z : B none × B (some i) | fillCone a i z.2 (a i) < cut z.1 i} :=
      measurableSet_lt ((fillCone_measurable _ _ _).comp measurable_snd) ((hCut _).comp measurable_fst)
    have hh2 : MeasurableSet {z : B none × B (some i) | rawFailed (a i) (fuel i) (fillCone a i z.2)} :=
      rawFailed_measurable _ _ _ (fun _ => (fillCone_measurable _ _ _).comp measurable_snd)
    convert hh1.compl.union hh2 using 1
    ext z
    simp only [K,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
    tauto
  let E : Set (Address Root g os L → ℝ) :=
    {get | other a get ∈ G ∧ ∀ i,
      get (a i) < cut (other a get) i → rawFailed (a i) (fuel i) get}
  have hE : MeasurableSet E := by
    have hEq : E = (other a) ⁻¹' G ∩
        ⋂ i, {get | get (a i) < cut (other a get) i → rawFailed (a i) (fuel i) get} := by
      ext get
      simp [E]
    rw [hEq]
    refine (hG.preimage (other_measurable a)).inter (MeasurableSet.iInter fun i => ?_)
    have hh1 : MeasurableSet {get : Address Root g os L → ℝ | get (a i) < cut (other a get) i} :=
      measurableSet_lt (measurable_pi_apply _) ((hCut _).comp (other_measurable a))
    have hh2 : MeasurableSet {get | rawFailed (a i) (fuel i) get} :=
      rawFailed_measurable _ _ (fun (x : Address Root g os L → ℝ) => x) measurable_pi_apply
    convert hh1.compl.union hh2 using 1
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
    tauto
  have heq : (flatten (assignCone a)) ⁻¹' E =
      {x : ∀ i, B i | x none ∈ G ∧ ∀ i, (x none, x (some i)) ∈ K i} := by
    ext x
    let F := flatten (assignCone a) x
    have hF : other a F = x none := by
      funext q
      obtain ⟨q,hq⟩ := q
      change x (assignCone a q) ⟨q,rfl⟩ = x none ⟨q,hq⟩
      let l : {i : Option I // assignCone a q = i} := ⟨assignCone a q,rfl⟩
      let r : {i : Option I // assignCone a q = i} := ⟨none,hq⟩
      exact congrArg (fun j : {i : Option I // assignCone a q = i} =>
        x j.1 ⟨q,j.2⟩) (show l = r from Subtype.ext hq)
    have hEq (i : I) :
        F (a i) = fillCone a i (x (some i)) (a i) ∧
        (rawFailed (a i) (fuel i) F ↔ rawFailed (a i) (fuel i) (fillCone a i (x (some i)))) := by
      refine ⟨(cone_fill_flatten a hide x i _ (self_cone _)).symm,?_⟩
      unfold rawFailed
      rw [branch_congr (a i) (fuel i) (hCap i) _ _
        (fun q hq => (cone_fill_flatten a hide x i q hq).symm)]
    change (other a F ∈ G ∧ ∀ i, F (a i) < cut (other a F) i →
        rawFailed (a i) (fuel i) F) ↔
      (x none ∈ G ∧ ∀ i, fillCone a i (x (some i)) (a i) < cut (x none) i →
          rawFailed (a i) (fuel i) (fillCone a i (x (some i))))
    simp only [hF,(hEq _).1,(hEq _).2]
  change (Measure.pi (fun _ : Address Root g os L => μ)) E = _
  rw [← (flatten_preserves μ (assignCone a)).measure_preimage hE.nullMeasurableSet,heq]
  change (Measure.pi M) _ = _
  rw [option_pi_dynamic_keep M G hG K hK]
  congr

end Concrete

end
end JSP960.BookSingleSurvival.CompetitionConditioning
