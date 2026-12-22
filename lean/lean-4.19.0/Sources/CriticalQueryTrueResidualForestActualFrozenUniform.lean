module

public import CriticalQueryTrueResidualForestActualFrozenLabelEquiv
public import CriticalQueryActualLateNativeReferenceTailFibre
public import CriticalQueryActualLatePositiveCut
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem finite_uniform_given_event_is_uniform_fibre
    {X : Type*} [Fintype X] [Nonempty X] (A : X→Prop)
    [Fintype {x // A x}] [Nonempty {x // A x}]
    (hA : 0<eventProb (uniformFinite X) A) (f : X→ℝ) :
    pathMean (nativeConditionalFiniteLaw (uniformFinite X) A hA) f=
      pathMean (uniformFinite {x // A x}) (fun x=>f x.val) := by
  classical
  let U := (univ : Finset X).subtype A
  have hU : (univ : Finset {x // A x})=U := by ext x; simp [U]
  have hCard : (Fintype.card {x // A x}:ℝ)=((univ.filter A).card:ℝ) := by
    exact_mod_cast Fintype.card_subtype A
  have hX : (Fintype.card X:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD : (Fintype.card {x // A x}:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEvt : eventProb (uniformFinite X) A=(Fintype.card {x // A x}:ℝ)/(Fintype.card X:ℝ) := by
    unfold eventProb uniformFinite
    rw [←sum_filter,sum_const,nsmul_eq_mul,hCard]
    ring
  unfold pathMean
  rw [hU]
  change _ = ∑ x ∈ (univ : Finset X).subtype A,(1/(Fintype.card {x // A x}:ℝ))*f x.val
  rw [Finset.sum_subtype_eq_sum_filter (fun x=>(1/(Fintype.card {x // A x}:ℝ))*f x)]
  change (∑ x,(tiltedMass (uniformFinite X) (vetoWeight A) x)*f x)=
    ∑ x∈univ.filter A,(1/(Fintype.card {x // A x}:ℝ))*f x
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  rw [tiltedMass,mean_vetoWeight,hEvt]
  by_cases hx : A x
  · simp [hx,vetoWeight,uniformFinite]
    field_simp
    exact Or.inl trivial
  · simp [hx,vetoWeight]

theorem forest_uniform_law_through_equiv {Y Z : Type*}
    [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z] [DecidableEq Y] (u : Z≃Y) :
    mapLaw (uniformFinite Z) u=uniformFinite Y := by
  apply eqLaw_of_mass
  funext x
  change (∑ f,if u f=x then (uniformFinite Z).mass f else 0)=(uniformFinite Y).mass x
  rw [sum_eq_single (u.symm x)]
  · rw [ite_eq_left (u.apply_symm_apply x)]
    exact congrArg (fun n : ℕ=>1/(n:ℝ)) (Fintype.card_congr u)
  · intro j _ hj
    exact ite_eq_right (fun h=>hj (u.eq_symm_apply.symm.mp h))
  · simp

set_option maxHeartbeats 1800000 in
theorem uniform_frozen_forest_labeling_fibre
    {X P Q : Type*} [Fintype P] [Fintype Q] [Fintype X] [DecidableEq X]
    (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (e : Q→X) (heR : ∀ q,e q∈R) (he : Function.Injective e) (keep : SimpleGraph P→Prop)
    (f₀ : ForestPhysicalRetained (residualClosedHole G R (univ.image e)) G keep) :
    let Y := ForestPhysicalRetained (residualClosedHole G R (univ.image e)) G keep
    let Z := { f : P⊕Q→X // (∀ i,f i∈R) ∧ Function.Injective f ∧
      (∀ q,f (.inr q)=e q) ∧
      (∀ p q,¬G.Adj (f (.inl p)) (f (.inr q))) ∧ keep (G.comap (f ∘ Sum.inl)) }
    letI : Fintype Z := Fintype.ofFinite Z
    letI : Fintype Y := Fintype.ofFinite Y
    letI : Nonempty Y := ⟨f₀⟩
    letI : Nonempty Z := ⟨(forest_frozen_labeling_equiv R G e heR he keep).symm f₀⟩
    mapLaw (uniformFinite Z) (forest_frozen_labeling_equiv R G e heR he keep)=uniformFinite Y := by
  intro Y Z
  let u : Z≃Y := forest_frozen_labeling_equiv R G e heR he keep
  exact @forest_uniform_law_through_equiv Y Z (Fintype.ofFinite Y) (Fintype.ofFinite Z)
    ⟨f₀⟩ ⟨u.symm f₀⟩ (Classical.decEq Y) u

#print axioms finite_uniform_given_event_is_uniform_fibre
#print axioms uniform_frozen_forest_labeling_fibre
end
end JSP960.CriticalQuery.FixedSample
