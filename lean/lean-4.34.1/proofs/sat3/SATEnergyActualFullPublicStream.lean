module

public import SATEnergyNestedActualWordReads
@[expose] public section

/-! Equality of actual measures at every nested finite depth implies
equality on the complete public edge stream. The compatibility
equations are built into the stream type, so cylinder intersections
really are single deeper cylinders, not assertions modulo unknown null sets. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory MeasurableSpace Set Function
namespace Response.SATModel.EnergyBridge

section
variable {A : ℕ→Type} [∀ n,MeasurableSpace (A n)]
  (π : (i j : ℕ)→i≤j→A j→A i)
  (hπ : ∀ i j (h : i≤j),Measurable (π i j h))

abbrev CoherentReadStream := {x : (n : ℕ)→A n // ∀ i j (h : i≤j),π i j h (x j)=x i}

def streamEval (n : ℕ) (s : CoherentReadStream π) : A n := s.1 n

theorem streamEval_measurable (n : ℕ) : Measurable (streamEval π n) :=
  (measurable_pi_apply n).comp measurable_subtypeVal

def streamCylinders : Set (Set (CoherentReadStream π)) :=
  {S | ∃ (n : ℕ) (T : Set (A n)),MeasurableSet T ∧ S=streamEval π n ⁻¹' T}

theorem streamCylinders_generate :
    (inferInstance : MeasurableSpace (CoherentReadStream π))=generateFrom (streamCylinders π) := by
  let ms := fun n => (inferInstance : MeasurableSpace (A n)).comap (streamEval π n)
  change MeasurableSpace.comap (Subtype.val : CoherentReadStream π→((n : ℕ)→A n))
    (inferInstance : MeasurableSpace ((n : ℕ)→A n))=_
  rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  change (⨆ n,ms n)=_
  rw [← generateFrom_iUnion_measurableSet]
  congr 1
  ext U
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨T,hT,he⟩ := hn
    exact ⟨n,T,hT,he.symm⟩
  · rintro ⟨n,T,hT,rfl⟩
    exact mem_iUnion.mpr ⟨n,⟨T,hT,rfl⟩⟩

include hπ in
theorem streamCylinders_pi : IsPiSystem (streamCylinders π) := by
  rintro _ ⟨i,S,hS,rfl⟩ _ ⟨j,T,hT,rfl⟩ _
  let n := max i j
  let P := π i n (le_max_left _ _)
  let Q := π j n (le_max_right _ _)
  refine ⟨n,(P ⁻¹' S)∩(Q ⁻¹' T),(hπ _ _ _ hS).inter (hπ _ _ _ hT),?_⟩
  ext u
  change (streamEval π i u∈S ∧ streamEval π j u∈T) ↔
    (P (streamEval π n u)∈S ∧ Q (streamEval π n u)∈T)
  rw [show P (streamEval π n u)=streamEval π i u from u.2 i n _,
    show Q (streamEval π n u)=streamEval π j u from u.2 j n _]

include hπ in
theorem coherentStream_measure_ext (μ ν : Measure (CoherentReadStream π)) [IsFiniteMeasure μ]
    (h : ∀ n,Measure.map (streamEval π n) μ=Measure.map (streamEval π n) ν) : μ=ν := by
  have hU : (⋃ _ : ℕ, (univ : Set (CoherentReadStream π)))=univ := by
    ext x
    exact ⟨fun _=>trivial,fun _=>mem_iUnion.mpr ⟨0,trivial⟩⟩
  refine Measure.ext_of_generateFrom_of_iUnion (streamCylinders π) (fun _=>univ)
    (streamCylinders_generate π) (streamCylinders_pi π hπ) hU
    (fun _=>⟨0,univ,MeasurableSet.univ,Set.preimage_univ.symm⟩) (fun _=>measure_ne_top _ _) ?_
  rintro _ ⟨n,S,hS,rfl⟩
  rw [← Measure.map_apply (streamEval_measurable π n) hS,h n,
    Measure.map_apply (streamEval_measurable π n) hS]
end

abbrev SignedLiteralStream := CoherentReadStream (fun _ _ h=>projectSignedReport h)

def actualVariableNamedStream (w : RootVariableWorld×ℕ) : SignedLiteralStream :=
  ⟨fun n=>atPortLabel (actualVariableNamedRead n w),by
    intro i j h
    exact (congrFun (actualVariableLabel_nested i j h) w).symm⟩

def actualClauseNamedStream (w : SignedClauseWorld×ℕ) : SignedLiteralStream :=
  ⟨fun n=>atPortLabel (actualClauseNamedRead n w),by
    intro i j h
    exact (congrFun (actualClauseLabel_nested i j h) w).symm⟩

theorem actualVariableNamedStream_measurable : Measurable actualVariableNamedStream :=
  (Measurable.of_eval (fun n=>(measurable_of_countable atPortLabel).comp
    (actualVariableNamedRead_measurable n))).subtype_mk

theorem actualClauseNamedStream_measurable : Measurable actualClauseNamedStream :=
  (Measurable.of_eval (fun n=>(measurable_of_countable atPortLabel).comp
    (actualClauseNamedRead_measurable n))).subtype_mk

theorem actualNamedWorld_shared_stream :
    Measure.map actualVariableNamedStream actualVariableNamedWorldLaw =
      Measure.map actualClauseNamedStream actualClauseNamedWorldLaw := by
  apply coherentStream_measure_ext (fun _ _ h=>projectSignedReport h)
  · intro i j h
    exact measurable_of_countable _
  · intro d
    rw [Measure.map_map (streamEval_measurable _ _) actualVariableNamedStream_measurable,
      Measure.map_map (streamEval_measurable _ _) actualClauseNamedStream_measurable]
    exact (actualVariableNamedRead_label d).trans (actualClauseNamedRead_label d).symm

#print axioms coherentStream_measure_ext
#print axioms actualNamedWorld_shared_stream
end Response.SATModel.EnergyBridge
