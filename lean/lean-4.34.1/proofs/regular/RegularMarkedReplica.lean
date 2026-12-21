module

public import RegularMarkedPins
public import RegularMarks
@[expose] public section

/-! The two tapes are independent in the local reference law. The
matching itself is shared, so the two-replica kernel pays 1/d only once. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Marked

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V] {n d : ℕ}

def replica (π : W → ℝ) (x : W × W) := π x.1 * π x.2

def replicaKernel (K : Kernel d W) : Kernel d (W × W) :=
  fun i j x y => (d:ℝ) * (K i j x.1 y.1 * K i j x.2 y.2)

def either (f : (V → W) → Prop) (x : V → W × W) :=
  f (Prod.fst ∘ x) ∨ f (Prod.snd ∘ x)

theorem replica_total (π : W → ℝ) (hπ : ∑ x, π x = 1) :
    ∑ y, replica π y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [replica,← mul_sum,hπ,mul_one]

omit [Fintype W] in
theorem either_reads {P : Pattern n d} (f : (Fin n → W) → Prop) (hf : reads P f) :
    reads P (either f) := by
  intro x y he
  exact or_congr (hf _ _ fun v hv => congrArg Prod.fst (he v hv))
    (hf _ _ fun v hv => congrArg Prod.snd (he v hv))

theorem replica_mean (π : W → ℝ) (f g : (V → W) → ℝ) :
    mean (replica π) (fun x => f (Prod.fst ∘ x) * g (Prod.snd ∘ x)) =
      mean π f * mean π g := by
  let e : (V → W × W) ≃ ((V → W) × (V → W)) :=
    ⟨fun x => (Prod.fst ∘ x,Prod.snd ∘ x),fun y v => (y.1 v,y.2 v),
      fun _ => rfl,fun _ => rfl⟩
  let h (z : (V → W) × (V → W)) :=
    ((∏ v, π (z.1 v)) * f z.1) * ((∏ v, π (z.2 v)) * g z.2)
  calc
    _ = ∑ x, h (e x) := by
      refine sum_congr rfl fun x _ => ?_
      unfold replica h
      rw [prod_mul_distrib,mul_mul_mul_comm]
      rfl
    _ = ∑ z, h z := e.sum_comp h
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [h,mean,← mul_sum,← sum_mul]

omit [Fintype W] in
theorem replica_weight (K : Kernel d W) (x : Fin n → W × W) (P : Pattern n d) :
    weight (replicaKernel K) x P = (d:ℝ)^P.card *
      (weight K (Prod.fst ∘ x) P * weight K (Prod.snd ∘ x) P) := by
  simp only [weight,replicaKernel,prod_mul_distrib,prod_const,Function.comp_apply]

private theorem mean_linear (π : W → ℝ) (c : ℝ) (f g h : (V → W) → ℝ) :
    mean π (fun x => c * (f x + g x - h x)) = c * (mean π f + mean π g - mean π h) := by
  unfold mean
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem either_mean (π : W → ℝ) (K : Kernel d W) (P : Pattern n d)
    (f : (Fin n → W) → Prop) :
    let a := mean π (fun y => weight K y P)
    let b := mean π (localWeight K P f)
    mean (replica π) (localWeight (replicaKernel K) P (either f)) =
      (d:ℝ)^P.card * (2*a*b-b^2) := by
  let g (x : Fin n → W) := weight K x P
  let h := localWeight K P f
  let pair (u v : (Fin n → W) → ℝ) := fun x : Fin n → W × W =>
    u (Prod.fst ∘ x) * v (Prod.snd ∘ x)
  have he : localWeight (replicaKernel K) P (either f) =
      fun x => (d:ℝ)^P.card * (pair g h x + pair h g x - pair h h x) := by
    funext x
    simp only [localWeight,either,replica_weight,pair,g,h]
    split_ifs <;> first | tauto | ring
  rw [he,mean_linear (replica π) _ (pair g h) (pair h g) (pair h h)]
  unfold pair
  rw [replica_mean,replica_mean,replica_mean]
  unfold g h
  ring

theorem complement_mean (π : W → ℝ) (K : Kernel d W) (P : Pattern n d)
    (f : (Fin n → W) → Prop) :
    mean π (localWeight K P (fun x => ¬f x)) =
      mean π (fun y => weight K y P) - mean π (localWeight K P f) := by
  unfold mean
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : f x <;> simp [localWeight,h]

theorem pair_expectation (π : W → ℝ) (K : Kernel d W) (P : Pattern n d)
    (f : (Fin n → W) → Prop) (i : ℕ) {I : Type} [Fintype I] (x : I → ℝ) (b : ℕ → ℝ)
    (hcard : P.card = i+1)
    (htotal : mean π (fun y => weight K y P) = (1 + traceExcess x i) / (d:ℝ)^(i+1))
    (hban : mean π (localWeight K P f) =
      (if i < 2 then 1 + traceExcess x i else b i) / (d:ℝ)^(i+1)) :
    mean (replica π) (localWeight (replicaKernel K) P (either f)) =
      pairFactor x b i / (d:ℝ)^(i+1) := by
  simp only [either_mean,htotal,hban,hcard,pairFactor]
  by_cases hd : (d:ℝ) = 0
  · simp [hd]
  split <;> field_simp
  ring

#print axioms pair_expectation
end Response.Regular.PairingLimit.Marked
