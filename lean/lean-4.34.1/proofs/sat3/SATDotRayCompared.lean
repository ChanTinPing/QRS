module

public import SATDotRayMerge
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open Observation
open ER (Law UnitInterval)
set_option maxHeartbeats 2000000

theorem charge_Jensen {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℕ → ℕ → ℝ) (hc : ∀ s t, Continuous (fun z => f z s t)) (n : ℕ) :
    charge n (fun s t => ∫ z, f z s t ∂μ) ≤ ∫ z, charge n (f z) ∂μ := by
  have ht (i j : ℕ) : Integrable (fun z => coeff i * (f z (i+2) j)^2) μ := by
    have hp : Continuous (fun z : X => (f z (i+2) j)^2) := (hc (i+2) j).pow 2
    have hC : Continuous (fun _ : X => coeff i) := continuous_const
    exact compact_int (hC.mul hp)
  unfold charge
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  apply sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  apply sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Jensen (hc _ _)) (by unfold coeff;positivity)

variable {ρ σ : Law} {M N A B : ChannelLaw}

theorem move_near (ha : Live A) (n : ℕ) (f : ℕ → ℕ → ℝ)
    (h₀ : ∀ i, f 0 i = 0) (h₁ : ∀ i, f 1 i = 0) :
    charge n (fun s t => ∫ z, shift z.1.val f s t ∂A.toMeasure) ≤ charge n f := by
  obtain ⟨_,hs,ha,-⟩ := ha
  refine (charge_Jensen A.toMeasure (fun z => shift z.1.val f)
    (fun s t => shiftCont f s t) n).trans ?_
  have hi : Integrable (fun z : Input => charge n (shift z.1.val f)) A.toMeasure := by
    apply compact_int
    unfold charge shift SATSign.Schur.binTest SATSign.Schur.binMass
    fun_prop
  have h := integral_mono_ae hi (integrable_const (charge n f)) (by
    filter_upwards [(ha.safe hs).1] with z hz
    exact shift_near hz z.1.property.2 n f h₀ h₁)
  simpa using h

theorem physical_near (ha : Live A) (hm : Calibrated σ M) (hn : Calibrated σ N) (n : ℕ) :
    charge n (propagated M N A) ≤ charge n (deltaF M N) := by
  have hd := ha
  obtain ⟨_,_,_,he⟩ := hd
  rw [show propagated M N A = _ from funext (fun s => funext (merge_delta A M N he s))]
  exact move_near ha n _ (fun i => (two_zero hm hn i).1) (fun i => (two_zero hm hn i).2)

theorem bounded_Q (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N) :
    BddAbove (Set.range (fun a : {a : ChannelLaw // Live a} => Q M N a.val)) := by
  refine ⟨2 * P M N (pureArm M) (pureArm M),?_⟩
  rintro _ ⟨⟨A,h⟩,rfl⟩
  have ht := P_lim hr hm hn (pure_live hr hm)
  have he : propagated M N (pureArm M) = deltaF M N := by rw [propagated,pure_merge,pure_merge]
  rw [he] at ht
  have hu := le_of_tendsto_of_tendsto' (P_lim hr hm hn h) ht (physical_near h hm hn)
  obtain ⟨_,hs,ha,-⟩ := h
  exact (range_Q hr hm hn hs ha).2.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem real_comparison (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) (hb : Live B) :
    Q M N A ≤ Q M N B + 0.0002 * P M N (pureArm M) (pureArm M) +
      2 * diff M N A B / 0.0002 := by
  have h₁ := suple hr hm hn (bounded_Q hr hm hn) ha
  have h₂ := suple hr hm hn (bounded_Q hr hm hn) hb
  obtain ⟨_,hs,ha,-⟩ := ha
  obtain ⟨_,ht,hb,-⟩ := hb
  exact compare_Q hr hm hn hs ha ht hb h₁ h₂

#print axioms real_comparison
end Response.SAT.Reflection.Ray
