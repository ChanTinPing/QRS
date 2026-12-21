module

public import SATEnergyCountedPoisson
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
@[expose] public section

/-!
# Counted child lists form a standard Borel space

Encode a counted list by its declared length and a countable sequence
padded with one fixed value. The padding condition is measurable; the
two exact coding operations are measurable. Nothing about the finite
or infinite probability laws is changed by this coding.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open MeasureTheory

private theorem standardBorel_pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let _ := upgradeStandardBorel Y
  let t : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  let _ : TopologicalSpace X := t
  exact ⟨⟨t,⟨by
      rw [borel_comap,← eq_borel_upgradeStandardBorel Y]
      exact e.measurableEmbedding.comap_eq.symm⟩,e.toEquiv.polishSpace_induced⟩⟩

variable {X : Type} [MeasurableSpace X] (x₀ : X)

def padOK (p : ℕ × (ℕ → X)) := ∀ i, p.1 ≤ i → p.2 i = x₀
def padRecord (p : CountedReport X) : ℕ × (ℕ → X) :=
  (p.1,fun i => if h : i < p.1 then p.2 ⟨i,h⟩ else x₀)
def unpadRecord (p : ℕ × (ℕ → X)) : CountedReport X := ⟨p.1,fun i => p.2 i.val⟩

theorem padRecord_measurable : Measurable (padRecord x₀) := by
  apply measurable_of_sigma_components
  intro n
  refine measurable_const.prodMk (Measurable.of_eval (fun i => ?_))
  by_cases h : i < n
  · change Measurable (fun a : Fin n → X => if hi : i<n then a ⟨i,hi⟩ else x₀)
    simpa only [dite_eq_left h] using (measurable_pi_apply (⟨i,h⟩ : Fin n))
  · change Measurable (fun a : Fin n → X => if hi : i<n then a ⟨i,hi⟩ else x₀)
    simpa only [dite_eq_right h] using (measurable_const : Measurable (fun _ : Fin n → X => x₀))

theorem unpadRecord_measurable : Measurable (unpadRecord (X := X)) := by
  intro s hs
  let f (k : ℕ) (p : ℕ × (ℕ → X)) : CountedReport X := ⟨k,fun i => p.2 i.val⟩
  have hf (k : ℕ) : Measurable (f k) :=
    (measurable_sigma_mk_of k).comp (Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp measurable_snd))
  have he : unpadRecord ⁻¹' s = ⋃ k, (Prod.fst ⁻¹' {k}) ∩ ((f k) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨p.1,rfl,h⟩
    · rintro ⟨k,hk,h⟩
      subst k
      exact h
  rw [he]
  exact MeasurableSet.iUnion (fun k => (measurable_fst (measurableSet_singleton k)).inter (hf k hs))

theorem padOK_measurable [StandardBorelSpace X] : MeasurableSet {p | padOK x₀ p} := by
  apply Measurable.setOf
  unfold padOK
  apply Measurable.forall
  intro i
  have h : Measurable (fun p : ℕ × (ℕ → X) => p.1 ≤ i) :=
    (measurable_of_countable (fun n : ℕ => n ≤ i)).comp measurable_fst
  exact h.imp (Measurable.eq ((measurable_pi_apply i).comp measurable_snd) measurable_const)

def countedPaddedEquiv : CountedReport X ≃ᵐ {p // padOK x₀ p} where
  toFun p := ⟨padRecord x₀ p,fun _ h => dite_eq_right (not_lt_of_ge h)⟩
  invFun p := unpadRecord p.val
  left_inv p := by
    cases p with
    | mk k fn =>
      have he : (fun i : Fin k => if h : i.val < k then fn ⟨i.val,h⟩ else x₀) = fn :=
        funext (fun i => by rw [dite_eq_left i.isLt])
      change (⟨k,fun i : Fin k => if h : i.val < k then fn ⟨i.val,h⟩ else x₀⟩ : CountedReport X) =
        ⟨k,fn⟩
      rw [he]
  right_inv p := by
    apply Subtype.ext
    change padRecord x₀ (unpadRecord p.val) = p.val
    refine Prod.ext rfl ?_
    funext i
    change (if h : i<p.val.1 then p.val.2 i else x₀) = p.val.2 i
    by_cases h : i<p.val.1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h,p.property i (le_of_not_gt h)]
  measurable_toFun := (padRecord_measurable x₀).subtype_mk
  measurable_invFun := unpadRecord_measurable.comp measurable_subtypeVal

theorem countedReport_standardBorel [StandardBorelSpace X] (x : X) : StandardBorelSpace (CountedReport X) := by
  let _ : StandardBorelSpace {p // padOK x p} := (padOK_measurable x).standardBorel
  exact standardBorel_pull (countedPaddedEquiv x)

#print axioms countedPaddedEquiv
#print axioms countedReport_standardBorel
end Response.SATModel.EnergyBridge
