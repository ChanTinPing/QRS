module

public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal

theorem iid_clock_coordinates_unit {I : Type*} [Fintype I] :
    ∀ᵐ x : I → ℝ ∂(Measure.pi (fun _ : I => clockMeasure)),
      ∀ i, x i ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ x : ℝ ∂clockMeasure,x ∈ Ioc (0:ℝ) 1 := by
    unfold clockMeasure
    exact ae_restrict_mem measurableSet_Ioc
  apply Filter.eventually_all.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (i:=i) (μ:=fun _ : I => clockMeasure)).eventually h

theorem iid_restrict_unit_box {I : Type*} [Fintype I] :
    (Measure.pi (fun _ : I => clockMeasure)).restrict (Set.univ.pi (fun _ => Icc (0:ℝ) 1)) =
      Measure.pi (fun _ : I => clockMeasure) := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [iid_clock_coordinates_unit (I:=I)] with x hx
  exact Set.mem_univ_pi.mpr (fun i => Ioc_subset_Icc_self (hx i))
end JSP960.BookPrivateCavity

