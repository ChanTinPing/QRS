module

public import SATEnergyPortBill
@[expose] public section

open scoped Classical NNReal BoundedContinuousFunction
noncomputable section
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {A X J W : Type} [Fintype A] [Fintype X] [Fintype W] [Nonempty X] {n : ℕ}

omit [Fintype W] in
theorem uniform_head_mass (i : Fin n) (p : Probe.Law A) (w : X → Fin n → A)
    (u : A → Option J) (tags : W → Fin n → J) (e : W → Fin n → A)
    (he : ∀ z k b, u b = some (tags z k) ↔ b=e z k)
    (pick : W → X → Prop) [∀ z, DecidablePred (pick z)]
    (hkeep : ∀ x z, pick z x → w x = e z) (B : ℝ) (hB : 0 ≤ B)
    (q : Fin n → SimplexRow A) (z : W) :
    (weight (fun z => fun k : OtherSlots i => tags z k.val)
      (fun z => (Nat.card {x // pick z x} : ℝ) * B / ∏ k : OtherSlots i, p.w (e z k.val))
        (fun k => cutRow u (q k.val)) z : ℝ) =
      Fintype.card X * B * avg (Probe.uniform X) (fun x => if pick z x then likelihood w p i q x else 0) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₁ (k : OtherSlots i) :
      (compactPosteriorCoeff (tags z k.val) (cutRow u (q k.val)) : ℝ) = (q k.val).val (e z k.val) := by
    change ((fibreWeight u (q k.val).val (some (tags z k.val))).toNNReal : ℝ) = _
    rw [singleton_cut u (tags z k.val) _ (he z k.val),Real.coe_toNNReal _ ((q k.val).property.1 _)]
  let val := ∏ k : OtherSlots i, (q k.val).val (e z k.val) / p.w (e z k.val)
  have h₂ (x : X) : (if pick z x then likelihood w p i q x else 0) =
      if pick z x then val else 0 := by
    by_cases hx : pick z x
    · simp only [hx,ite_true,likelihood_product,hkeep x z hx,val]
    · simp [hx]
  have h₃ : 0 ≤ (Nat.card {x // pick z x} : ℝ) * B / ∏ k : OtherSlots i, p.w (e z k.val) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (prod_nonneg fun _ _ => p.nonneg _)
  have hc : (∑ x, if pick z x then val else 0) = (Nat.card {x // pick z x} : ℝ) * val := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [weight,NNReal.coe_mul,Real.coe_toNNReal _ h₃,NNReal.coe_prod,h₁,
    avg,Probe.uniform,h₂,← mul_sum,hc]
  rw [mul_assoc (Fintype.card X : ℝ) B,mul_left_comm (Fintype.card X : ℝ),← mul_assoc (Fintype.card X : ℝ),
    mul_inv_cancel₀ hn,one_mul]
  unfold val
  rw [prod_div_distrib]
  ring

variable [Nonempty A] [Countable J]

theorem uniform_bound (i : Fin n) (v : ProbabilityMeasure (SimplexRow A))
    (p : Probe.Law A) (hp : ∀ a, 0 < p.w a)
    (hb : ∀ a, (∫ q,q.val a ∂(v : Measure (SimplexRow A))) = p.w a)
    (w : X → Fin n → A) (u : A → Option J) (f : UnitTest A)
    (g : CompactPosterior J →ᵇ ℝ) (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q))
    (tags : W → Fin n → J) (e : W → Fin n → A)
    (he : ∀ z k b, u b = some (tags z k) ↔ b=e z k)
    (pick : W → X → Prop) [∀ z, DecidablePred (pick z)]
    (hu : ∀ x z t, pick z x → pick t x → z=t)
    (hkeep : ∀ x z, pick z x → w x = e z) (B : ℝ) (hB : 0 ≤ B) :
    charge (fun z => fun k : OtherSlots i => tags z k.val) (fun z => tags z i)
      (fun z => (Nat.card {x // pick z x} : ℝ) * B / ∏ k : OtherSlots i, p.w (e z k.val))
      g (fun _ => cutLaw u v) ≤ Fintype.card X * B *
        (3 + ∫ q,fromWords (Probe.uniform X) w p i f q ∂Measure.pi (fun _ => (v : Measure _))) := by
  apply bill i v p hp hb (Probe.uniform X) w _ f u g
  intro q
  rw [read_as_likelihood]
  exact selected f u g hf (fun z => tags z i) (fun z => e z i) (fun z => (he z i _).mpr rfl)
    _ _ (mul_nonneg (Nat.cast_nonneg _) hB) _ _ _ (likelihood_nn w p i q)
    pick hu (fun x z h => congrFun (hkeep x z h).symm i)
    (uniform_head_mass i p w u tags e he pick hkeep B hB q)

#print axioms uniform_bound
end Response.SATModel.ReverseReport.PortHead
