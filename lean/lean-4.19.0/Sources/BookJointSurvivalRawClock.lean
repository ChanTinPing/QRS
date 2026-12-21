module

public import PriorityClockLaw
public import Mathlib.Tactic
@[expose] public section

/-! Raw time cutoffs for a finite family of genuine distinct-clock paths. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set JSP960.PriorityClockLaw
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

/-- Restrict any injective path to its own clocks: outside clocks do not
change the factorial order probability. This is not independence between
two paths. -/
theorem ordered_path_probability {d : ℕ} (path : Fin d ↪ I) :
    clockMeasure μ {x : I → ℝ | StrictMono (x ∘ path)} =
      (d.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let A := {i : I // i ∈ Set.range path}
  let B := {i : I // i ∉ Set.range path}
  let : Fintype A := Subtype.fintype _
  let : Fintype B := Subtype.fintype _
  let e : Fin d ≃ A := Equiv.ofInjective (⇑path) path.injective
  let S : Set ((A → ℝ) × (B → ℝ)) := chamber e ×ˢ (Set.univ : Set (B → ℝ))
  have hS : MeasurableSet S := (measurable_chamber e).prod MeasurableSet.univ
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (· ∈ Set.range path)
  have hpre : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (· ∈ Set.range path)) ⁻¹' S =
      {x : I → ℝ | StrictMono (x ∘ path)} := by
    ext x
    simp only [S,Set.mem_preimage,MeasurableEquiv.piEquivPiSubtypeProd_apply,Set.mem_prod,
      Set.mem_univ,and_true,chamber,Set.mem_ofPred_eq]
    rfl
  rw [← hpre]
  calc
    _ = ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : B => μ)) S :=
      hm.measure_preimage hS.nullMeasurableSet
    _ = _ := by
      change ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : B => μ))
        (chamber e ×ˢ Set.univ) = _
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact uniform_rank μ e

/-- Even if paths overlap, a union bound costs only their number times the
exact one-path order probability. -/
theorem raw_depth_union_bound {d : ℕ} {P : Type*}
    (paths : Finset P) (clocks : P → Fin d ↪ I) :
    clockMeasure μ (⋃ p ∈ paths, {x : I → ℝ | StrictMono (x ∘ clocks p)}) ≤
      (paths.card : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  calc
    _ ≤ ∑ p ∈ paths, clockMeasure μ {x : I → ℝ | StrictMono (x ∘ clocks p)} :=
      measure_biUnion_finset_le _ _
    _ = _ := by simp [ordered_path_probability]

/-- A statically enumerable forest with r roots and at most B labeled
choices per step gives the standard raw cutoff r B^d / d factorial.
Invalid strings are filtered out; valid ones have distinct clocks. -/
theorem branching_raw_depth_union_bound {d r B : ℕ}
    (valid : Fin r × (Fin d → Fin B) → Prop)
    (clocks : {s // valid s} → Fin d ↪ I) :
    clockMeasure μ (⋃ p : {s // valid s}, {x : I → ℝ | StrictMono (x ∘ clocks p)}) ≤
      ((r*B^d : ℕ) : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let : Fintype {s // valid s} := Subtype.fintype _
  have h := raw_depth_union_bound μ (Finset.univ : Finset {s // valid s}) clocks
  simp only [Finset.mem_univ, Set.iUnion_true, Finset.card_univ] at h
  have hC := Fintype.card_le_of_injective Subtype.val
    (Subtype.val_injective : Function.Injective (Subtype.val : {s // valid s} → _))
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hC
  apply h.trans
  gcongr



/-- A deterministic candidate table at the handoff: each step selects
one of B slots of the current resource. A slot names a physical clock
and the next resource, or is empty. No slot reads the priorities. -/
def rawWalk {R C : Type*} {B : ℕ}
    (slots : R → Fin B → Option (C × R)) (start : R) : List (Fin B) → Option (List C)
  | [] => some []
  | i :: is =>
    match slots start i with
    | none => none
    | some (c,next) =>
      match rawWalk slots next is with
      | none => none
      | some cs => some (c :: cs)

theorem rawWalk_length {R C : Type*} {B : ℕ}
    (slots : R → Fin B → Option (C × R)) (start : R)
    {is : List (Fin B)} {cs : List C} (h : rawWalk slots start is = some cs) :
    cs.length = is.length := by
  induction is generalizing start cs with
  | nil => simpa [rawWalk] using congrArg (Option.map List.length) h.symm
  | cons i is ih =>
    cases hS : slots start i with
    | none => simp [rawWalk,hS] at h
    | some p =>
      obtain ⟨c,next⟩ := p
      cases hW : rawWalk slots next is with
      | none => simp [rawWalk,hS,hW] at h
      | some cs' =>
        have he : c :: cs' = cs := by simpa [rawWalk,hS,hW] using h
        subst cs
        simp only [List.length_cons,ih _ hW]

/-- A realised depth witness consists of an actual walk in the static
table and decreasing clock order along that walk. No no-repeat
hypothesis is built into the event; the strict order implies it. -/
def decreasingWalkEvent {R : Type*} {r B : ℕ} (roots : Fin r → R)
    (slots : R → Fin B → Option (I × R)) (d : ℕ) : Set (I → ℝ) :=
  {x | ∃ (a : Fin r) (is : List (Fin B)) (cs : List I), is.length = d ∧
    rawWalk slots (roots a) is = some cs ∧
    cs.Pairwise (fun i j => x j < x i)}

theorem static_walk_raw_depth_bound {R : Type*} {r B : ℕ} (roots : Fin r → R)
    (slots : R → Fin B → Option (I × R)) (d : ℕ) :
    clockMeasure μ (decreasingWalkEvent roots slots d) ≤
      ((r*B^d : ℕ) : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  classical
  let valid : Fin r × (Fin d → Fin B) → Prop := fun s =>
    ∃ cs, rawWalk slots (roots s.1) (List.ofFn s.2) = some cs ∧ cs.Nodup
  let W := {s // valid s}
  let cs : W → List I := fun s => Classical.choose s.2
  have hc (s : W) : rawWalk slots (roots s.val.1) (List.ofFn s.val.2) = some (cs s) ∧
      (cs s).Nodup := Classical.choose_spec s.2
  have hLen (s : W) : (cs s).length = d := by
    simpa only [List.length_ofFn] using rawWalk_length slots (roots s.val.1) (hc s).1
  let cl : W → Fin d ↪ I := fun s => {
    toFun := fun j => (cs s).get (Fin.cast (hLen s).symm j.rev)
    inj' := (List.nodup_iff_injective_get.mp (hc s).2).comp
      ((Fin.cast_injective _).comp (Fin.revPerm : Equiv.Perm (Fin d)).injective) }
  apply (measure_mono ?_).trans (branching_raw_depth_union_bound μ valid cl)
  intro x hx
  obtain ⟨a,is,ls,hL,hWalk,hOrd⟩ := hx
  let g : Fin d → Fin B := fun j => is.get (Fin.cast hL.symm j)
  have hList : List.ofFn g = is := by
    subst d
    exact List.ofFn_get is
  have hnodup : ls.Nodup := hOrd.imp (fun h => by rintro rfl; exact (lt_irrefl _) h)
  let s : W := ⟨(a,g),⟨ls,by simpa only [hList] using hWalk,hnodup⟩⟩
  have hSame : cs s = ls :=
    Option.some.inj (((hc s).1).symm.trans (by simpa only [s,hList] using hWalk))
  apply Set.mem_iUnion.mpr
  refine ⟨s,?_⟩
  change StrictMono (x ∘ (cl s))
  intro i j hij
  change x ((cs s).get (Fin.cast (hLen s).symm i.rev)) <
    x ((cs s).get (Fin.cast (hLen s).symm j.rev))
  have hOrder : (cs s).Pairwise (fun i j => x j < x i) := hSame.symm ▸ hOrd
  exact List.pairwise_iff_get.mp hOrder _ _ (Fin.rev_lt_rev.mpr hij)


end JSP960.BookJointSurvival

