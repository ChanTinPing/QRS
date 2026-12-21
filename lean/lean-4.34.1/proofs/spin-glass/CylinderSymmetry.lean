module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Sign symmetry of the subsequential values

Assume that for each finite set of coordinates a measure-preserving map
fixes those coordinates and eventually negates the sequence. The limsup
of the sequence is then almost surely the negative of its liminf.
No independence assumption on the underlying measure is needed.
-/

namespace CylinderSymmetry
open MeasureTheory Filter
open scoped Topology

variable {I : Type} {μ : Measure (I → ℝ)} [IsFiniteMeasure μ]

/-- Determine the measures restricted to two events by testing finite
cylinders. The transformation is allowed to depend on the cylinder. -/
theorem restrict_eq {A B : Set (I → ℝ)} (ha : MeasurableSet A)
    (h : ∀ S : Finset I, ∃ T : (I → ℝ) → (I → ℝ), MeasurePreserving T μ μ ∧
      (∀ x, ∀ i ∈ S, T x i = x i) ∧ (∀ᵐ x ∂μ, T x ∈ A ↔ x ∈ B)) :
    μ.restrict A = μ.restrict B := by
  have test (s : Set (I → ℝ)) (hs : s ∈ measurableCylinders (fun _ : I => ℝ)) :
      μ.restrict A s = μ.restrict B s := by
    have hm := MeasurableSet.of_mem_measurableCylinders hs
    obtain ⟨S,U,_,he⟩ := (mem_measurableCylinders s).mp hs
    obtain ⟨T,hT,hfix,ht⟩ := h S
    have hf (x : I → ℝ) : T x ∈ s ↔ x ∈ s := by
      have ht' : S.restrict (T x) = S.restrict x := funext fun i => hfix x i i.property
      rw [he, mem_cylinder, mem_cylinder, ht']
    rw [Measure.restrict_apply hm, Measure.restrict_apply hm]
    calc
      μ (s ∩ A) = μ.map T (s ∩ A) := by rw [hT.map_eq]
      _ = μ (s ∩ B) := by
        rw [Measure.map_apply hT.measurable (hm.inter ha)]
        apply measure_congr
        filter_upwards [ht] with x hx
        exact and_congr (hf x) hx
  exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders test (test _ (univ_mem_measurableCylinders _))

/-- The event X < Y has the same restricted measure as Y < X, so it
has measure zero. -/
theorem le_of_swap {X Y : (I → ℝ) → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hs : ∀ S : Finset I, ∃ T : (I → ℝ) → (I → ℝ), MeasurePreserving T μ μ ∧
      (∀ x, ∀ i ∈ S, T x i = x i) ∧ (∀ᵐ x ∂μ, X (T x) = Y x ∧ Y (T x) = X x)) :
    ∀ᵐ x ∂μ, Y x ≤ X x := by
  let A := {x | X x < Y x}
  let B := {x | Y x < X x}
  have ha : MeasurableSet A := measurableSet_lt hx hy
  have he : μ.restrict A = μ.restrict B := by
    apply restrict_eq ha
    intro S
    obtain ⟨T,hT,hfix,ht⟩ := hs S
    refine ⟨T,hT,hfix,?_⟩
    filter_upwards [ht] with x h
    change X (T x) < Y (T x) ↔ Y x < X x
    rw [h.1,h.2]
  have hh := congrArg (fun ν : Measure (I → ℝ) => ν A) he
  have hem : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x h =>
    lt_asymm (show X x < Y x from h.1) (show Y x < X x from h.2)
  rw [Measure.restrict_apply ha, Measure.restrict_apply ha, Set.inter_self, hem,
    measure_empty] at hh
  rw [ae_iff]
  simpa only [not_le] using hh

noncomputable def upper (f : ℕ → (I → ℝ) → ℝ) (x : I → ℝ) := limsup (fun n => f n x) atTop
noncomputable def lower (f : ℕ → (I → ℝ) → ℝ) (x : I → ℝ) := liminf (fun n => f n x) atTop

theorem symmetry {f : ℕ → (I → ℝ) → ℝ} (hm : ∀ n, Measurable (f n))
    (hb : ∀ n x, |f n x| ≤ 1)
    (hs : ∀ S : Finset I, ∃ T : (I → ℝ) → (I → ℝ), MeasurePreserving T μ μ ∧
      (∀ x, ∀ i ∈ S, T x i = x i) ∧ (∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n (T x) = - f n x)) :
    ∀ᵐ x ∂μ, upper f x = -lower f x := by
  let X := upper f
  let Y := upper (fun n x => -f n x)
  have hx : Measurable X := Measurable.limsup hm
  have hy : Measurable Y := Measurable.limsup (fun n => (hm n).neg)
  have hh (S : Finset I) : ∃ T : (I → ℝ) → (I → ℝ), MeasurePreserving T μ μ ∧
      (∀ x, ∀ i ∈ S, T x i = x i) ∧ (∀ᵐ x ∂μ, X (T x) = Y x ∧ Y (T x) = X x) := by
    obtain ⟨T,hT,hfix,ht⟩ := hs S
    refine ⟨T,hT,hfix,?_⟩
    filter_upwards [ht] with x h
    exact ⟨limsup_congr h, limsup_congr (h.mono fun n hn => by simp only [hn, neg_neg])⟩
  have h₁ := le_of_swap hx hy hh
  have h₂ : ∀ᵐ x ∂μ, X x ≤ Y x := by
    apply le_of_swap hy hx
    intro S
    obtain ⟨T,hT,hfix,ht⟩ := hh S
    exact ⟨T,hT,hfix,ht.mono fun _ h => h.symm⟩
  filter_upwards [h₁,h₂] with x hxy hyx
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => f n x) :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hb n x)).2)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => f n x) :=
    ⟨-1,eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hb n x)).1)⟩
  have hn : Antitone (fun a : ℝ => -a) := fun _ _ h => neg_le_neg h
  exact (le_antisymm hyx hxy).trans (hn.map_liminf_of_continuousAt (fun n => f n x)
    continuous_neg.continuousAt hu.isCoboundedUnder_ge hl).symm

/-- For a bounded sequence with symmetric extrema, failure to converge
to zero implies a positive limsup. -/
theorem positive {f : ℕ → ℝ} (hb : ∀ n, |f n| ≤ 1)
    (he : limsup f atTop = - liminf f atTop) (hn : ¬ Tendsto f atTop (𝓝 0)) :
    0 < limsup f atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hb n)).2)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨-1,eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hb n)).1)⟩
  by_contra! h
  exact hn (tendsto_of_le_liminf_of_limsup_le (by linarith) h hu hl)

end CylinderSymmetry
