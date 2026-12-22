module

public import TrueFourCycleAnnotatedFirstReadTransfer
@[expose] public section

/-! Physical registration and alias annotations cost no additional
clock draws. The stopped encoder is the same adaptive permutation
as the unannotated full encoder; it leaves every not-yet-read
logical priority untouched. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K V E A Z : Type*} [DecidableEq Q] [DecidableEq K]

theorem encode_pure_tail (kind : Q→K) (P : Program Q V A) (f : A→Z)
    (s : Seen Q K) (x : Tape Q K V) :
    encode kind (Eager.bind P (fun a => .stop (f a))) s x = encode kind P s x := by
  induction P generalizing s x with
  | stop a => rfl
  | ask q cont ih =>
    cases hs : s (kind q) with
    | none => simp only [Eager.bind,encode,hs,ih]
    | some r =>
      by_cases h : r=q <;> simp only [Eager.bind,encode,hs,h,ite_true,ite_false,ih]

omit [DecidableEq Q] in
theorem projected_readProgram_reads (P : AnnotatedProgram Q V E A) (x : Q→V) :
    (P.readProgram.run x).1=(P.queryProgram.run x).1 := by
  induction P with
  | stop a => rfl
  | emit e next ih => simp only [readProgram,queryProgram,Eager.run_bind,Program.run,List.append_nil,ih]
  | ask q e next ih =>
    simp only [readProgram,queryProgram,Eager.run_bind,Program.run,List.append_nil,ih]

theorem encode_readProgram_eq (kind : Q→K) (P : AnnotatedProgram Q V E A)
    (s : Seen Q K) (x : Tape Q K V) :
    encode kind P.readProgram s x = encode kind P.queryProgram s x := by
  induction P generalizing s x with
  | stop a => rfl
  | emit e next ih => simp only [readProgram,queryProgram,encode_pure_tail,ih]
  | ask q e next ih =>
    cases hs : s (kind q) with
    | none => simp only [readProgram,queryProgram,encode,hs,encode_pure_tail,ih]
    | some r =>
      by_cases h : r=q <;>
        simp only [readProgram,queryProgram,encode,hs,h,ite_true,ite_false,encode_pure_tail,ih]

theorem encode_stopped_markers_same (kind : Q→K) (P : AnnotatedProgram Q V E A)
    (s : SeenMarkers Q K E) (x : Tape Q K V) :
    encode kind (P.stopWithMarkers kind s).readProgram (eraseMarkers s) x =
      encode kind P.queryProgram (eraseMarkers s) x := by
  rw [encode_readProgram_eq,←encode_pure_tail kind _ stripAlias,
    stopped_queryProgram_exact,encode_stopped_same]

theorem marked_stopped_encode_exact (kind : Q→K) (P : AnnotatedProgram Q V E A)
    (x : Tape Q K V) :
    let Q₀ := P.stopWithMarkers kind (fun _ => none)
    let encode₀ := encode kind P.queryProgram (fun _ => none)
    Q₀.run (fun q => encode₀ x (.inr (kind q))) = Q₀.run (fun q => x (.inl q)) := by
  intro Q₀ encode₀
  have hR : encode kind Q₀.readProgram (fun _ => none) x=encode₀ x :=
    encode_stopped_markers_same kind P (fun _ => none) x
  have hNC : NoConflict kind (Q₀.readProgram.run (fun q => x (.inl q))).1 := by
    rw [projected_readProgram_reads]
    exact marked_stopped_reads_noConflict kind _ (fun _ => none) P
  have h := encode_run_eq_of_noConflict kind Q₀.readProgram x hNC
  rw [hR] at h
  simpa only [readProgram_run] using congrArg Prod.snd h

/-- Exact stopped signed expectation on the two product views, once
the encoder and the chosen score are measurable. These premises can
be checked using the *uncapped* ordinary query trace. -/
theorem marked_stopped_continuous_signed_exact [Fintype Q] [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : Q→K) (P : AnnotatedProgram Q ℝ E A)
    (score : List E×(A⊕((Q×E)×(Q×E)))→ℝ)
    (hEncoder : Measurable (encode kind P.queryProgram (fun _ => none)))
    (hScore : AEStronglyMeasurable (fun x : Tape Q K ℝ =>
      score ((P.stopWithMarkers kind (fun _ => none)).run (fun q => x (.inr (kind q)))))
      (PriorityClockLaw.clockMeasure μ)) :
    let Q₀ := P.stopWithMarkers kind (fun _ => none)
    (∫ x : Tape Q K ℝ,score (Q₀.run (fun q => x (.inr (kind q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape Q K ℝ,score (Q₀.run (fun q => x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  intro Q₀
  let ν := PriorityClockLaw.clockMeasure (I:=Q⊕K) μ
  let encode₀ := encode kind P.queryProgram (fun _ => none)
  let F (x : Tape Q K ℝ) := score (Q₀.run (fun q => x (.inr (kind q))))
  have hPres : MeasurePreserving encode₀ ν ν :=
    encode_preserves_continuous_clock_law μ kind P.queryProgram (fun _ => none) hEncoder
  have hM : AEStronglyMeasurable F (ν.map encode₀) := by rw [hPres.map_eq]; exact hScore
  have h := integral_map hEncoder.aemeasurable hM
  rw [hPres.map_eq] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    congrArg score (marked_stopped_encode_exact kind P x))))

end JSP960.TrueFourCycle.AnnotatedProgram

