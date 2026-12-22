module

public import TrueFourCycleAnnotatedTypeOwner
@[expose] public section

/-! Exact stopped signed measure transfer with the stronger stopping
key. Its scalar clock measure still uses independent replica slots;
the transducer merely decides whether the owner may continue. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q I K R V E A X : Type*}

def groupClip [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) (a : A) :
    GroupSeen Q I K E→List (Observed Q E)→List Q×(List E×(A⊕((Q×E)×(Q×E))))
  | _, [] => ([],[],.inl a)
  | s, .inl e::rest =>
    let r := groupClip base kind a s rest
    (r.1,e::r.2.1,r.2.2)
  | s, .inr (q,e)::rest =>
    match s (kind (base q)) with
    | none =>
      let r := groupClip base kind a (rememberMarker s (kind (base q)) (base q) (q,e)) rest
      (q::r.1,e::r.2.1,r.2.2)
    | some (i,first) =>
      if i=base q then
        let r := groupClip base kind a s rest
        (q::r.1,e::r.2.1,r.2.2)
      else ([],[],.inr (first,(q,e)))

theorem stopped_group_owner_readProgram_eq_clip [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) (get : Q→V)
    (s : GroupSeen Q I K E) (P : AnnotatedProgram Q V E A) :
    ((P.stopWithGroupOwner base kind s).readProgram.run get) =
      groupClip base kind (P.observedRun get).2 s (P.observedRun get).1 := by
  rw [show ((P.stopWithGroupOwner base kind s).readProgram.run get) =
    (((P.stopWithGroupOwner base kind s).queryProgram.run get).1,
      (P.stopWithGroupOwner base kind s).run get) from
      Prod.ext (projected_readProgram_reads _ _) (readProgram_run _ _)]
  induction P generalizing s with
  | stop _ => rfl
  | emit e p ih =>
    simp only [stopWithGroupOwner,queryProgram,run,observedRun,groupClip,←ih]
  | ask q e p ih =>
    cases hS : s (kind (base q)) with
    | none =>
      simp only [stopWithGroupOwner,hS,queryProgram,Program.run,run,observedRun,groupClip,←ih]
    | some z =>
      obtain ⟨i,z⟩ := z
      by_cases hI : i=base q <;>
        simp only [stopWithGroupOwner,hS,hI,ite_true,ite_false,queryProgram,Program.run,run,observedRun,
          groupClip,←ih]

theorem measurableFibers_group_stopped_readProgram
    [DecidableEq I] [DecidableEq K] [MeasurableSpace X] [Countable Q] [Countable E] [Countable A]
    (base : Q→I) (kind : I→K) (s : GroupSeen Q I K E) (P : AnnotatedProgram Q V E A)
    (get : X→Q→V) (h : MeasurableFibers (fun x=>P.observedRun (get x))) :
    MeasurableFibers (fun x=>(P.stopWithGroupOwner base kind s).readProgram.run (get x)) := by
  simpa only [stopped_group_owner_readProgram_eq_clip,Function.comp_def] using
    (h.comp (fun z=>groupClip base kind z.2 s z.1))

theorem exact_group_owner_stopped_signed [Fintype Q] [Fintype R]
    [Countable E] [Countable A] [DecidableEq Q] [DecidableEq R] [DecidableEq I] [DecidableEq K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (base : Q→I) (kind : I→K) (key : Q→R)
    (hKey : ∀ a b,key a=key b → kind (base a)=kind (base b))
    (hBase : ∀ a b,base a=base b → key a=key b → a=b)
    (P : AnnotatedProgram Q ℝ E A)
    (score : List E×(A⊕((Q×E)×(Q×E)))→ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape Q R ℝ=>P.observedRun (fun q=>x (.inr (key q)))))
    (hLogical : MeasurableFibers (fun x : Tape Q R ℝ=>P.observedRun (fun q=>x (.inl q)))) :
    let S := P.stopWithGroupOwner base kind (fun _=>none)
    (∫ x : Tape Q R ℝ,score (S.run (fun q=>x (.inr (key q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape Q R ℝ,score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  intro S
  let U := S.readProgram
  have hP := measurableFibers_group_stopped_readProgram base kind (fun _=>none) P
    (fun (x : Tape Q R ℝ) q=>x (.inr (key q))) hPhysical
  have hL := measurableFibers_group_stopped_readProgram base kind (fun _=>none) P
    (fun (x : Tape Q R ℝ) q=>x (.inl q)) hLogical
  have h := continuous_signed_exact_of_measurable_fibers μ key U (fun z=>score z.2)
    (hP.comp Prod.fst) hL
  have hNC (get : Q→ℝ) : NoConflict key (U.run get).1 := by
    unfold U
    rw [projected_readProgram_reads]
    exact group_owner_implies_scalar_read_conflict_free base kind key _
      (stopped_group_owner_read_properties base kind get (fun _=>none) P).2 hKey hBase
  have hEqP (x : Tape Q R ℝ) :
      physicalSigned key U (fun z=>score z.2) x=score (S.run (fun q=>x (.inr (key q)))) := by
    simp only [physicalSigned,hNC,ite_true,U,readProgram_run]
  have hEqL (x : Tape Q R ℝ) :
      logicalSigned key U (fun z=>score z.2) x=score (S.run (fun q=>x (.inl q))) := by
    simp only [logicalSigned,hNC,ite_true,U,readProgram_run]
  simpa only [hEqP,hEqL] using h

end JSP960.TrueFourCycle.AnnotatedProgram

