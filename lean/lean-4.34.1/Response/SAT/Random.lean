module

public import Response.SAT.Family
public import Response.SAT.State
public import Response.SAT.Tangent
@[expose] public section
open Filter Finset Real MeasureTheory
noncomputable section
namespace Response.SAT.Reflection
open Disk

structure Sound (μ : Measure State) : Prop where
  live : ∀ᵐ x ∂μ, good x
  left : Integrable (fun x => x.1.1.val⁻¹) μ
  right : Integrable (fun x => x.2.1.val⁻¹) μ

def energy (μ ν : Measure State) := ∫ p : State × State, field p.1 p.2 ∂μ.prod ν

theorem finite_energy {μ ν : Measure State} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Sound μ) (hn : Sound ν) :
    Integrable (fun p : State × State => field p.1 p.2) (μ.prod ν) := by
  apply ((hm.left.const_mul (2:ℝ)).mul_prod hn.right).mono' field_meas.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm.live,
    Measure.quasiMeasurePreserving_snd.ae hn.live] with p hp hq
  rw [norm_eq_abs]
  exact field_bound hp hq

variable {ι β : Type} [Fintype ι] [Fintype β]

theorem random (μ : ι → Measure State) [∀ i, IsProbabilityMeasure (μ i)]
    (hp : ∀ i, Sound (μ i)) :
    Positive (fun i j => energy (μ i) (μ j)) :=
  averaged μ (fun i => (hp i).live) field_sym field_meas
    (fun i j => finite_energy (hp i) (hp j)) tests

def marked (c d : ι → ℝ) (μ ν : ι → Measure State) :=
  ∑ i, ∑ j, c i*d j*energy (μ i) (ν j)

theorem marked_pos (μ : β → ι → Measure State) [∀ i j, IsProbabilityMeasure (μ i j)]
    (c : β → ι → ℝ) (hp : ∀ i j, Sound (μ i j)) :
    Positive (fun i j => marked (c i) (c j) (μ i) (μ j)) := by
  intro b
  let ν := fun p : β × ι => μ p.1 p.2
  have hh := random ν (fun p => hp p.1 p.2) (fun p => b p.1*c p.1 p.2)
  convert hh using 1
  simp only [marked,ν,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i' _
  apply sum_congr rfl
  intro j' _
  ring

theorem halves {H : ℝ → ℝ} (μ : ℝ → ι → Measure State)
    [∀ t i, IsProbabilityMeasure (μ t i)] (c : ℝ → ι → ℝ)
    (hp : ∀ t ∈ unit, ∀ i, Sound (μ t i))
    (he : ∀ s ∈ unit, ∀ t ∈ unit,
      H ((s+t)/2) = marked (c s) (c t) (μ s) (μ t)) : Gram H := by
  intro s hs t ht a b
  let x := fun i : Bool => if i then s else t
  have hx (i) : x i ∈ unit := by unfold x; split <;> assumption
  have h := marked_pos (fun i => μ (x i)) (fun i => c (x i))
    (fun i => hp _ (hx i)) (fun i => if i then a else -b)
  simp only [← he _ (hx _) _ (hx _)] at h
  simp only [Fintype.sum_bool,x,ite_true,Bool.false_eq_true,ite_false,
    show (s+s)/2=s by ring, show (t+t)/2=t by ring, add_comm t s] at h
  linarith only [h]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.halves
