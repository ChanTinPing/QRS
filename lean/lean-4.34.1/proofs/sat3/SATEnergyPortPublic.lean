module

public import SATEnergyPortUniform
public import SATEnergyPortMatch
@[expose] public section

/-! A finite public cohort can pay for any disjoint collection of
positive complete-word atoms which it represents exactly. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {X A B J W : Type} [Fintype X] [Fintype A] [Nonempty A] [Countable J]
    (t : X → PublicType) (w : ∀ x : X, Fin (t x).1 → A)
    (p : Probe.Law A) (v : ProbabilityMeasure (SimplexRow A)) (f : UnitTest A)

def groupRead (z : Name) : ℝ :=
  if _ : Nonempty (Group t z.1) then
    ∫ q,fromWords (Probe.uniform (Group t z.1)) (table t w z.1) p z.2 f q
      ∂Measure.pi (fun _ => (v : Measure (SimplexRow A))) else 0

variable (hp : ∀ a, 0 < p.w a)
    (hb : ∀ a, (∫ q,q.val a ∂(v : Measure (SimplexRow A))) = p.w a)
    (u : A → Option J) (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q))

include hp hb hf in
theorem group_nn (z : Name) : 0 ≤ 3 + groupRead t w p v f z := by
  unfold groupRead
  split
  · have h := uniform_bound z.2 v p hp hb (table t w z.1) u f g hf
      (fun a : Empty => nomatch a) (fun a => nomatch a) (fun a => nomatch a)
      (fun _ _ => False) (fun _ a => nomatch a) (fun _ a => nomatch a) 1 zero_le_one
    simp only [charge,finiteLikelihoodWeightedReport,finiteLikelihoodTotal,
      Fintype.sum_empty,zero_mul,integral_zero,mul_one] at h
    exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr Fintype.card_pos)
  · norm_num

variable [Fintype W] (π : A → B) (code : J → B) (sig : B → Bool)
    (ht : ∀ x k, sig (π (w x k)) = (t x).2 k)

include hp hb hf ht in
theorem group_budget (z : Name) (tags : W → Fin z.1.1 → J)
    (hv : ∀ a k, sig (code (tags a k)) = z.1.2 k)
    (hinj : Function.Injective tags)
    (hd : ∀ a k b, u b = some (tags a k) ↔ π b = code (tags a k))
    (hπ : Function.Injective π)
    (hs : ∀ a, 0 < seenCard t w π code z.1 (tags a))
    (B₀ : ℝ) (hB : 0 ≤ B₀) :
    charge (fun a => fun k : OtherSlots z.2 => tags a k.val) (fun a => tags a z.2)
      (fun a => (seenCard t w π code z.1 (tags a) : ℝ) * B₀ /
        ∏ k : OtherSlots z.2, fibreWeight u p.w (some (tags a k.val))) g (fun _ => cutLaw u v) ≤
      Fintype.card (Group t z.1) * B₀ * (3 + groupRead t w p v f z) := by
  let pick := fun a (y : Group t z.1) => ∀ k, π (table t w z.1 y k) = code (tags a k)
  have hc (a : W) : seenCard t w π code z.1 (tags a) =
      Nat.card {y : Group t z.1 // pick a y} := seen_eq t w π code sig ht z.1 _ (hv a)
  have hx (a : W) : Nonempty {y : Group t z.1 // pick a y} := by
    have h := hs a
    rw [hc,Nat.card_eq_fintype_card] at h
    exact Fintype.card_pos_iff.mp h
  cases isEmpty_or_nonempty W with
  | inl he =>
    simp only [charge,finiteLikelihoodWeightedReport,finiteLikelihoodTotal,Fintype.sum_empty,
      zero_mul,integral_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (group_nn t w p v f hp hb u g hf z)
  | inr h =>
    let row := fun a => (hx a).some
    let : Nonempty (Group t z.1) := ⟨(row h.some).val⟩
    let e := fun a => table t w z.1 (row a).val
    have he (a k b) : u b = some (tags a k) ↔ b = e a k := by
      rw [hd,← (row a).property k,hπ.eq_iff]
    have hw (x a) (h : pick a x) : table t w z.1 x = e a :=
      funext fun k => (he a k _).mp ((hd _ _ _).mpr (h k))
    have hu (x a b) (ha : pick a x) (hbx : pick b x) : a = b := by
      apply hinj
      funext k
      exact Option.some.inj (((hd a k _).mpr (ha k)).symm.trans ((hd b k _).mpr (hbx k)))
    have hm (a k) : fibreWeight u p.w (some (tags a k)) = p.w (e a k) :=
      singleton_cut _ _ _ (he a k) _
    simp only [hc,hm,groupRead,dite_eq_left (inferInstance : Nonempty (Group t z.1))]
    exact uniform_bound z.2 v p hp hb _ u f g hf tags e he pick hu hw B₀ hB

#print axioms group_budget
end Response.SATModel.ReverseReport.PortHead
