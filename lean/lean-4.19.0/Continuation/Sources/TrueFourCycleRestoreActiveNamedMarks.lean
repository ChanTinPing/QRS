module

public import TrueFourCycleRestorePackedMarkAveraged
public import TrueFourCycleRestoreFiveResourceLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.Catalog JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem restore_named_mark_actual_active {off : Offer→Bool} (os : List Offer) (T : Offer)
    (hm : T∈os) (hT : off T=true) :
    MeasurePreserving (fun z : RestoreNamed off os→ℝ=>restoreNamedMark z T)
      (Measure.pi (fun _ : RestoreNamed off os=>clockMeasure)) clockMeasure := by
  let i : RestoreNamed off os := ⟨⟨T,List.mem_toFinset.mpr hm⟩,hT⟩
  have h : T∈os.toFinset ∧ off T=true := ⟨List.mem_toFinset.mpr hm,hT⟩
  simpa only [restoreNamedMark,dite_eq_left h,i] using
    restore_one_named_clock clockMeasure i

theorem restore_named_mark_actual_pair {off : Offer→Bool} (os : List Offer) (T U : Offer)
    (hTm : T∈os) (hUm : U∈os) (hT : off T=true) (hU : off U=true) (hTU : T≠U) :
    MeasurePreserving (fun z : RestoreNamed off os→ℝ=>(restoreNamedMark z T,restoreNamedMark z U))
      (Measure.pi (fun _ : RestoreNamed off os=>clockMeasure)) (clockMeasure.prod clockMeasure) := by
  let i : RestoreNamed off os := ⟨⟨T,List.mem_toFinset.mpr hTm⟩,hT⟩
  let j : RestoreNamed off os := ⟨⟨U,List.mem_toFinset.mpr hUm⟩,hU⟩
  have hTi : T∈os.toFinset ∧ off T=true := ⟨List.mem_toFinset.mpr hTm,hT⟩
  have hUj : U∈os.toFinset ∧ off U=true := ⟨List.mem_toFinset.mpr hUm,hU⟩
  have hIJ : i≠j := fun h=>hTU (congrArg (fun x : RestoreNamed off os=>x.val.val) h)
  simpa only [restoreNamedMark,dite_eq_left hTi,dite_eq_left hUj,i,j] using
    restore_two_named_clocks clockMeasure i j hIJ

theorem restore_named_mark_actual_time_box {off : Offer→Bool} (os : List Offer) (T : Offer) :
    ∀ᵐ z : RestoreNamed off os→ℝ ∂(Measure.pi (fun _ : RestoreNamed off os=>clockMeasure)),
      restoreNamedMark z T∈Set.Icc (0:ℝ) 1 := by
  by_cases h : T∈os.toFinset ∧ off T=true
  · have hA : ∀ᵐ t ∂clockMeasure,t∈Set.Ioc (0:ℝ) 1 := by
      unfold clockMeasure
      exact ae_restrict_mem measurableSet_Ioc
    exact (restore_named_mark_actual_active os T (List.mem_toFinset.mp h.1) h.2).quasiMeasurePreserving.ae
      (hA.mono fun _ hx=>⟨hx.1.le,hx.2⟩)
  · exact Eventually.of_forall fun z => by
      rw [restoreNamedMark, dite_eq_right h]
      exact ⟨le_rfl, zero_le_one⟩

theorem restore_sparse_law_probabilities {I J : Type*} (A : Set I) (e : A↪J)
    (ν : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)] (i : I) :
    IsProbabilityMeasure (restoreSparseLaw A e ν i) := by
  by_cases hi : i∈A
  · simpa only [restoreSparseLaw,dite_eq_left hi] using (inferInstance : IsProbabilityMeasure (ν (e ⟨i,hi⟩)))
  · simpa only [restoreSparseLaw,dite_eq_right hi] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0:ℝ)))

theorem restore_sparse_off_lifetime_tail_zero {I J : Type*}
    (A : Set I) (e : A↪J) (ν : J→Measure ℝ) (i : I) (hi : i∉A) (t : ℝ) (ht : 0≤t) :
    offLifetimeTail (restoreSparseLaw A e ν i) t=0 := by
  simp [restoreSparseLaw,hi,offLifetimeTail,measurableSet_Ioi,not_lt.mpr ht]

theorem restore_sparse_law_missing_ae {I J : Type*} [Fintype I] [Fintype J]
    (A : Set I) (e : A↪J) (ν : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)] :
    ∀ᵐ z : I→ℝ ∂(Measure.pi (restoreSparseLaw A e ν)),∀ i∉A,z i=0 := by
  have hh : ∀ᵐ z : J→ℝ ∂(Measure.pi ν),∀ i∉A,restoreSparseRead A e z i=0 :=
    Eventually.of_forall fun z i hi=>by rw [restoreSparseRead,dite_eq_right hi]
  rw [←(restore_sparse_read_preserving A e ν).map_eq,
    ae_map_iff (restore_sparse_read_preserving A e ν).measurable.aemeasurable]
  · exact hh
  · have hM (i : I) : MeasurableSet {z : I→ℝ | z i=0} :=
      (measurableSet_singleton (0:ℝ)).preimage (measurable_pi_apply i)
    have hS : {z : I→ℝ | ∀ i∉A,z i=0} =
        ⋂ i : {i : I // i∉A},{z : I→ℝ | z i.val=0} := by ext z; simp
    rw [hS]
    exact MeasurableSet.iInter fun i=>hM i.val

end
end JSP960.TrueFourCycle
