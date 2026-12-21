module

public import BookPrivateCavitySameMStaticMultiRootOrientationEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

theorem sum_real_indicator_as_subtype {X : Type*} [Fintype X] (p : X→Prop) [DecidablePred p] (f : X→ℝ) :
    (∑ x,if p x then f x else 0)=∑ x : {x // p x},f x.1 := by
  rw [←Finset.sum_filter]
  symm
  rw [←Finset.sum_subtype_eq_sum_filter]
  simp

theorem pairColourE_as_uniform_orientation {V J : Type*} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (H : (J→Bool)→Prop)
    (e : {s // H s} ≃ {q // colourPairAllowed A r₀ q p})
    (f : (Bool→V→Bool)→ℝ) :
    pairColourE A r₀ p f=
      (letI : DecidablePred H := Classical.decPred _
       (∑ s : {s // H s},f (e s).1)/(Fintype.card {s // H s}:ℝ)) := by
  classical
  unfold pairColourE pairColourIndicator
  have h (g : (Bool→V→Bool)→ℝ) :
      (∑ q : Bool→V→Bool,(if colourPairAllowed A r₀ q p then 1 else 0)*g q)=
        ∑ s : {s // H s},g (e s).1 := by
    calc
      _ = ∑ q : Bool→V→Bool,if colourPairAllowed A r₀ q p then g q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        split <;> simp
      _ = ∑ t : {q // colourPairAllowed A r₀ q p}, g t.1 :=
        sum_real_indicator_as_subtype _ _
      _ = _ := (e.sum_comp (fun t=>g t.1)).symm
  rw [h f]
  have hz := h (fun _=>1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hz
  rw [hz]

end JSP960.BookPrivateCavity.SameM
