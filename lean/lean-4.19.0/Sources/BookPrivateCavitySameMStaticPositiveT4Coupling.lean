module


public import BookSingleSurvivalObservable
public import BookJointSurvivalFirstRead
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open MeasureTheory Set
open JSP960.BookSingleSurvival JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Continuous JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Observable JSP960.BookJointSurvival.FirstRead
open scoped ENNReal
universe u v w z
variable {O : Type u} {K : Type v} {V : Type w} {A : Type z}
variable [Fintype O] [Fintype K] [DecidableEq O] [DecidableEq K] [MeasurableSpace V]

theorem t4_firstRead_abs_mass (μ : Measure V) [IsProbabilityMeasure μ]
    (kind : O → K) (P : Program O V A) (success : A → Prop)
    (hPlan : ∀ e, MeasurableSet {x | encodePlan kind P (fun _ => none) x = e})
    (hReal : MeasurableSet {x : Tape O K V | success (P.run (fun o => x (.inr (kind o)))).2}) :
    let ν := Measure.pi (fun _ : O⊕K => μ)
    |(ν {x : Tape O K V | success (P.run (fun o=>x (.inr (kind o)))).2}).toReal -
      (ν {x : Tape O K V | success (P.run (fun o=>x (.inl o))).2}).toReal| ≤
      (ν {x : Tape O K V | ¬ NoConflict kind (P.run (fun o=>x (.inl o))).1}).toReal := by
  let ν := Measure.pi (fun _ : O⊕K => μ)
  let R : Set (Tape O K V) := {x | success (P.run (fun o=>x (.inr (kind o)))).2}
  let S : Set (Tape O K V) := {x | success (P.run (fun o=>x (.inl o))).2}
  let B : Set (Tape O K V) := {x | ¬ NoConflict kind (P.run (fun o=>x (.inl o))).1}
  let Ψ := encode kind P (fun _ => none)
  change |(ν R).toReal-(ν S).toReal| ≤(ν B).toReal
  have hpre := (encode_preserves_law μ kind P (fun _ => none) hPlan).measure_preimage hReal.nullMeasurableSet
  change ν (Ψ ⁻¹' R) = ν R at hpre
  rw [←hpre]
  have hCon (x : Tape O K V) (hx : x∉B) : x∈Ψ ⁻¹' R ↔ x∈S := by
    change success (P.run (fun o=>Ψ x (.inr (kind o)))).2 ↔ success (P.run (fun o=>x (.inl o))).2
    have hx' : NoConflict kind (P.run (fun o=>x (.inl o))).1 := not_not.mp hx
    rw [encode_run_eq_of_noConflict kind P x hx']
  have h₁ : Ψ ⁻¹' R ⊆ S ∪ B := by
    intro x hx
    by_cases h : x∈B
    · exact Or.inr h
    · exact Or.inl ((hCon x h).mp hx)
  have h₂ : S ⊆ (Ψ ⁻¹' R) ∪ B := by
    intro x hx
    by_cases h : x∈B
    · exact Or.inr h
    · exact Or.inl ((hCon x h).mpr hx)
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    ((measure_mono h₁).trans (measure_union_le S B) : ν (Ψ ⁻¹' R) ≤ ν S + ν B)
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    ((measure_mono h₂).trans (measure_union_le (Ψ ⁻¹' R) B) : ν S ≤ ν (Ψ ⁻¹' R) + ν B)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₁' h₂'
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem t4_book_sharedAbs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (children : O → List O) (fuel : ℕ) (roots : List (ℝ × List O)) :
    let μK := Measure.pi (fun _ : K=>μ)
    let μO := Measure.pi (fun _ : O=>μ)
    let B := book children fuel roots
    |(μK {x : K→ℝ | (B.run (x ∘ kind)).2=true}).toReal -
      (μO {x : O→ℝ | (B.run x).2=true}).toReal| ≤
      (μO {x : O→ℝ | ¬NoConflict kind (B.run x).1}).toReal := by
  let B := book children fuel roots
  let R : Set (K→ℝ) := {x | (B.run (x ∘ kind)).2=true}
  let S : Set (O→ℝ) := {x | (B.run x).2=true}
  let Bad : Set (O→ℝ) := {x | ¬NoConflict kind (B.run x).1}
  let ν := Measure.pi (fun _ : O⊕K=>μ)
  have hR : MeasurableSet R := book_run_event_measurable children fuel roots (fun x=>x ∘ kind)
    (fun o=>measurable_pi_apply (kind o)) (fun r=>r.2=true)
  have hS : MeasurableSet S := book_run_event_measurable children fuel roots id
    (fun o=>measurable_pi_apply o) (fun r=>r.2=true)
  have hBad : MeasurableSet Bad := book_run_event_measurable children fuel roots id
    (fun o=>measurable_pi_apply o) (fun r=>¬NoConflict kind r.1)
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : O⊕K=>ℝ)
  have he := measurePreserving_sumPiEquivProdPi (fun _ : O⊕K=>μ)
  have hLeft (Z : Set (O→ℝ)) (hZ : MeasurableSet Z) :
      ν {x : Tape O K ℝ | (fun o=>x (.inl o))∈Z} = (Measure.pi (fun _ : O=>μ)) Z := by
    have hs : {x : Tape O K ℝ | (fun o=>x (.inl o))∈Z} = e ⁻¹' (Z ×ˢ univ) := by
      ext x
      simp [e,MeasurableEquiv.sumPiEquivProdPi,Equiv.sumPiEquivProdPi]
    rw [hs]
    rw [he.measure_preimage (hZ.prod MeasurableSet.univ).nullMeasurableSet,Measure.prod_prod,measure_univ,mul_one]
  have hRight :
      ν {x : Tape O K ℝ | (fun k=>x (.inr k))∈R} = (Measure.pi (fun _ : K=>μ)) R := by
    have hs : {x : Tape O K ℝ | (fun o=>x (.inr o))∈R} = e ⁻¹' (univ ×ˢ R) := by
      ext x
      simp [e,MeasurableEquiv.sumPiEquivProdPi,Equiv.sumPiEquivProdPi]
    rw [hs]
    rw [he.measure_preimage (MeasurableSet.univ.prod hR).nullMeasurableSet,Measure.prod_prod,measure_univ,one_mul]
  have h := t4_firstRead_abs_mass μ kind B (fun b=>b=true)
    (eager_plan_fibers_measurable _ _ _ _)
    (book_run_event_measurable children fuel roots (fun (x : Tape O K ℝ) o=>x (.inr (kind o)))
      (fun o=>measurable_pi_apply (Sum.inr (kind o))) (fun r=>r.2=true))
  change |(ν {x : Tape O K ℝ | (fun k=>x (.inr k))∈R}).toReal -
     (ν {x : Tape O K ℝ | (fun o=>x (.inl o))∈S}).toReal| ≤
     (ν {x : Tape O K ℝ | (fun o=>x (.inl o))∈Bad}).toReal at h
  rwa [hRight,hLeft _ hS,hLeft _ hBad] at h

end JSP960.BookPrivateCavity.SameM

