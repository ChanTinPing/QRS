import BookJointSurvivalCutProgram

/-!
The independent side of a retained cut program factors only over
disjoint logical occurrence spaces. On the true side all physical
clock types remain shared.
-/

namespace JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open MeasureTheory Set
open scoped BigOperators ENNReal

def readdress {O Q V A : Type*} (f : O → Q) : Program O V A → Program Q V A
  | .stop a => .stop a
  | .ask o cont => .ask (f o) (fun x => readdress f (cont x))

theorem run_readdress {O Q V A : Type*} (f : O → Q) (p : Program O V A) (get : Q → V) :
    (readdress f p).run get =
      ((p.run (get ∘ f)).1.map f,(p.run (get ∘ f)).2) := by
  induction p with
  | stop a => rfl
  | ask o cont ih => simp [readdress,Program.run,ih,Function.comp_def]

def combinedChecks {J V : Type*} {C : J → Type*}
    (program : (j : J) → Program (C j) V Bool) : List J → Program (Σ j, C j) V Bool
  | [] => .stop true
  | j :: js => bind (readdress (Sigma.mk j) (program j)) fun answer =>
    if answer then combinedChecks program js else .stop false

theorem combinedChecks_pass_iff {J V : Type*} {C : J → Type*}
    (program : (j : J) → Program (C j) V Bool) (checks : List J)
    (get : (Σ j, C j) → V) :
    ((combinedChecks program checks).run get).2 = true ↔
      ∀ j ∈ checks, ((program j).run (fun c => get ⟨j,c⟩)).2 = true := by
  induction checks with
  | nil => simp [combinedChecks,Program.run]
  | cons j js ih =>
    cases h : ((program j).run (fun c => get ⟨j,c⟩)).2 <;>
      simp [combinedChecks,run_bind,run_readdress,Function.comp_def,h,ih,Program.run,
        List.forall_mem_cons]

theorem combinedChecks_measurable {X J : Type*} [MeasurableSpace X] {C : J → Type*}
    [Fintype J] [∀ j, Fintype (C j)]
    (get : X → (Σ j, C j) → ℝ)
    (program : (j : J) → Program (C j) ℝ Bool) (checks : List J)
    (hRun : ∀ j, MeasurableFibers (fun x => (program j).run (fun c => get x ⟨j,c⟩))) :
    MeasurableFibers (fun x => (combinedChecks program checks).run (get x)) := by
  induction checks with
  | nil => exact MeasurableFibers.const ([],true)
  | cons j js ih =>
    let q := fun x => (combinedChecks program js).run (get x)
    let p := fun x => (program j).run (fun c => get x ⟨j,c⟩)
    let join : List (C j) × Bool → X → List (Σ j, C j) × Bool := fun a x =>
      if a.2 then (a.1.map (Sigma.mk j) ++ (q x).1,(q x).2)
      else (a.1.map (Sigma.mk j),false)
    have hJoin (a : List (C j) × Bool) : MeasurableFibers (join a) := by
      cases ha : a.2
      · simpa [join,ha] using MeasurableFibers.const (X := X) (a.1.map (Sigma.mk j),false)
      · simpa [join,ha,Function.comp_def] using
          ih.comp (fun q => (a.1.map (Sigma.mk j) ++ q.1,q.2))
    have hh := (hRun j).select join hJoin
    convert hh using 1
    funext x
    cases hp : (p x).2 <;>
      (simp only [p] at hp; simp [combinedChecks,run_bind,run_readdress,Function.comp_def,
        hp,join,p,q,Program.run])

set_option maxHeartbeats 650000 in
/-- Restriction of a product clock tape to an injected sublist is still
exactly the same independent clock law. -/
theorem clock_marginal_embedding {O I : Type*} [Fintype O] [Fintype I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : O ↪ I) :
    MeasurePreserving (fun x : I → ℝ => (fun o => x (e o)))
      (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) := by
  have hM : Measurable (fun (x : I → ℝ) (o : O) => x (e o)) :=
    measurable_pi_lambda _ (fun o => measurable_pi_apply (e o))
  refine ⟨hM,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hM (MeasurableSet.univ_pi hS)]
  classical
  let A := {i : I // i ∈ Set.range e}
  letI : Fintype A := Subtype.fintype _
  let e' : O ≃ A := Equiv.ofInjective (⇑e) e.injective
  let B := {i : I // i ∉ Set.range e}
  letI : Fintype B := Subtype.fintype _
  let b := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : I => ℝ) (fun i => i ∈ Set.range e)
  let c := MeasurableEquiv.piCongrLeft (fun _ : O => ℝ) e'.symm
  let OBox : Set (O → ℝ) := Set.univ.pi S
  have hBox : MeasurableSet OBox := MeasurableSet.univ_pi hS
  have hn := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ)
    (fun i => i ∈ Set.range e)
  have hC := measurePreserving_piCongrLeft (fun _ : O => μ) e'.symm
  have hEq : (fun (x : I → ℝ) (o : O) => x (e o)) ⁻¹' OBox =
      b ⁻¹' ((c ⁻¹' OBox) ×ˢ (Set.univ : Set (B → ℝ))) := by
    ext x
    simp only [b,c,MeasurableEquiv.piEquivPiSubtypeProd_apply,
      Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true]
    have hh : c (fun i => x i.val) = (fun o => x (e o)) := by
      funext o
      change (Equiv.piCongrLeft (fun _ : O => ℝ) e'.symm) (fun i => x i.val) o = x (e o)
      have h := Equiv.piCongrLeft_apply_apply (fun _ : O => ℝ) e'.symm
        (fun i => x i.val) (e' o)
      simpa only [Equiv.symm_apply_apply,e',Equiv.ofInjective_apply,Subtype.coe_mk] using h
    rw [hh]
  rw [show Set.univ.pi S = OBox by rfl, hEq]
  calc
    _ = ((Measure.pi fun _ : A => μ).prod
        (Measure.pi fun _ : B => μ)) ((c ⁻¹' OBox) ×ˢ Set.univ) :=
      hn.measure_preimage ((hBox.preimage c.measurable).prod
        MeasurableSet.univ).nullMeasurableSet
    _ = (Measure.pi fun _ : A => μ) (c ⁻¹' OBox) := by
      rw [Measure.prod_prod,measure_univ,mul_one]
    _ = (Measure.pi fun _ : O => μ) OBox := hC.measure_preimage hBox.nullMeasurableSet
    _ = _ := Measure.pi_pi _ _

/-- The private lane ignores all physical clocks. On that lane every
local program depends on its own disjoint occurrence block. -/
theorem private_checks_product {J K : Type*} [Fintype J] [Fintype K]
    {C : J → Type*} [∀ j, Fintype (C j)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (program : (j : J) → Program (C j) ℝ Bool) (checks : List J)
    (hAll : ∀ j, j ∈ checks)
    (hM : ∀ j, MeasurableSet {x : C j → ℝ | ((program j).run x).2 = true}) :
    PriorityClockLaw.clockMeasure μ {x : Tape (Σ j, C j) K ℝ |
      ((combinedChecks program checks).run (fun c => x (.inl c))).2 = true} =
      ∏ j, PriorityClockLaw.clockMeasure μ {x : C j → ℝ | ((program j).run x).2 = true} := by
  let e : (Σ j, C j) ↪ ((Σ j, C j) ⊕ K) := ⟨Sum.inl,Sum.inl_injective⟩
  let A : Set ((Σ j, C j) → ℝ) := {x | ∀ j, ((program j).run (fun c => x ⟨j,c⟩)).2 = true}
  have hA : MeasurableSet A := by
    change MeasurableSet {x : (Σ j, C j) → ℝ |
      ∀ j, ((program j).run (fun c => x ⟨j,c⟩)).2 = true}
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (hM j).preimage
      (measurable_pi_lambda (fun (x : (Σ j, C j) → ℝ) (c : C j) => x ⟨j,c⟩)
        (fun c => measurable_pi_apply (⟨j,c⟩ : Σ j, C j)))
  have hE : {x : Tape (Σ j, C j) K ℝ |
      ((combinedChecks program checks).run (fun c => x (.inl c))).2 = true} =
      (fun (x : Tape (Σ j, C j) K ℝ) c => x (e c)) ⁻¹' A := by
    ext x
    simp only [Set.mem_preimage,Set.mem_setOf_eq,A,combinedChecks_pass_iff]
    exact ⟨fun h j => h j (hAll j),fun h j _ => h j⟩
  rw [hE,(clock_marginal_embedding μ e).measure_preimage hA.nullMeasurableSet]
  exact block_probability_product μ C (fun j => {x | ((program j).run x).2 = true}) hM


/-- Put all retained requirements in a single genuine shared-type
program. If a conforming witness forces them to pass and has no repeated
off-core physical type, its conditional clock mass is at most the
product of their separate private probabilities. -/
theorem genuine_required_assays_le_product {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    {C : J → Type*} [∀ j, Fintype (C j)] [DecidableEq (Σ j, C j)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (program : (j : J) → Program (C j) ℝ Bool) (checks : List J)
    (hAll : ∀ j, j ∈ checks) (kind : (Σ j, C j) → K)
    (conforming : Set (Tape (Σ j, C j) K ℝ))
    (hTrueMeas : ∀ j, MeasurableFibers (fun (x : Tape (Σ j, C j) K ℝ) =>
      (program j).run (fun c => x (.inr (kind ⟨j,c⟩)))))
    (hPrivateMeas : ∀ j, MeasurableFibers (fun (x : C j → ℝ) => (program j).run x))
    (hPass : ∀ x ∈ conforming, ∀ j,
      ((program j).run (fun c => x (.inr (kind ⟨j,c⟩)))).2 = true)
    (hFresh : ∀ x ∈ conforming,
      NoConflict kind ((combinedChecks program checks).run (fun c => x (.inr (kind c)))).1) :
    PriorityClockLaw.clockMeasure μ conforming ≤
      ∏ j, PriorityClockLaw.clockMeasure μ {x : C j → ℝ | ((program j).run x).2 = true} := by
  have hT := (combinedChecks_measurable
      (fun (x : Tape (Σ j, C j) K ℝ) c => x (.inr (kind c)))
      program checks hTrueMeas).comp Prod.fst
  have hMeas : ∀ j, MeasurableFibers (fun (x : Tape (Σ j, C j) K ℝ) =>
      (program j).run (fun c => x (.inl ⟨j,c⟩))) := by
    intro j result
    exact (hPrivateMeas j result).preimage (measurable_pi_lambda
      (fun (x : Tape (Σ j, C j) K ℝ) c => x (.inl ⟨j,c⟩))
      (fun c => measurable_pi_apply (Sum.inl ⟨j,c⟩ : (Σ j, C j) ⊕ K)))
  have hP := (combinedChecks_measurable
      (fun (x : Tape (Σ j, C j) K ℝ) c => x (.inl c)) program checks hMeas).event
      (fun q => q.2 = true)
  calc
    _ ≤ PriorityClockLaw.clockMeasure μ {x : Tape (Σ j, C j) K ℝ |
        ((combinedChecks program checks).run (fun c => x (.inr (kind c)))).2 = true ∧
          NoConflict kind ((combinedChecks program checks).run (fun c => x (.inr (kind c)))).1} := by
      apply measure_mono
      intro x hx
      exact ⟨(combinedChecks_pass_iff program checks _).mpr (fun j _ => hPass x hx j),hFresh x hx⟩
    _ ≤ PriorityClockLaw.clockMeasure μ {x : Tape (Σ j, C j) K ℝ |
      ((combinedChecks program checks).run (fun c => x (.inl c))).2 = true} :=
      continuous_upper_of_measurable_trace μ kind (combinedChecks program checks)
        (fun q => q.2 = true) hT hP
    _ = _ := private_checks_product μ program checks hAll
      (fun j => (hPrivateMeas j).event (fun q => q.2 = true))


end JSP960.BookJointSurvival.FirstRead

