module

public import SATEnergyPortBudget
@[expose] public section

noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {X A B J : Type} [Fintype X] [Fintype A] [Nonempty A] [Countable J]
    (t : X → PublicType) (w : ∀ x : X, Fin (t x).1 → A)
    (p : Probe.Law A) (v : ProbabilityMeasure (SimplexRow A)) (f : UnitTest A)

theorem family_charge (hp : ∀ a, 0 < p.w a)
    (hb : ∀ a, (∫ q,q.val a ∂(v : Measure (SimplexRow A))) = p.w a)
    (u : A → Option J) (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q))
    (π : A → B) (code : J → B) (sig : B → Bool)
    (ht : ∀ x k, sig (π (w x k)) = (t x).2 k) (hπ : Function.Injective π)
    (U : Finset Name) (W : Name → Type) [∀ z, Fintype (W z)]
    (tags : ∀ z, W z → Fin z.1.1 → J)
    (hv : ∀ z a k, sig (code (tags z a k)) = z.1.2 k)
    (hinj : ∀ z, Function.Injective (tags z))
    (hd : ∀ z ∈ U, ∀ a k b, u b = some (tags z a k) ↔ π b = code (tags z a k))
    (hs : ∀ z ∈ U, ∀ a, 0 < seenCard t w π code z.1 (tags z a))
    (N : ℕ) :
    (∑ z ∈ U,charge (fun a => fun k : OtherSlots z.2 => tags z a k.val) (fun a => tags z a z.2)
      (fun a => (seenCard t w π code z.1 (tags z a) : ℝ) * (N:ℝ)⁻¹ /
        ∏ k : OtherSlots z.2, fibreWeight u p.w (some (tags z a k.val))) g (fun _ => cutLaw u v)) ≤
      (∑ x,∑ i : Fin (t x).1, (3 + groupRead t w p v f ⟨t x,i⟩)) * (N:ℝ)⁻¹ := by
  let H := fun z => 3 + groupRead t w p v f z
  have hn (x) (i : Fin (t x).1) : 0 ≤ H ⟨t x,i⟩ := group_nn t w p v f hp hb u g hf _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (family_bound t U H hn) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [mul_right_comm]
  exact group_budget t w p v f hp hb u g hf π code sig ht z _ (hv z) (hinj z)
    (hd z hz) hπ (hs z hz) _ (by positivity)

#print axioms family_charge
end Response.SATModel.ReverseReport.PortHead
