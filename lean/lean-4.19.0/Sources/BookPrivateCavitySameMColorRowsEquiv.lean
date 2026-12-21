module

public import BookPrivateCavitySameMColorRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

variable {V I : Type*}

def legalRowFiber (A : V→V→Bool) (l r : V→Bool) :=
  { p : (V→Bool) × (V→Bool) //
      rowOK A p.1 p.2 ∧ ∀ x,rowShape p.1 p.2 x=rowShape l r x }

def componentOrientationEquiv (A : V→V→Bool) (l r : V→Bool) (h0 : rowOK A l r)
    (comp : V→I) (rep : I→V)
    (hrep : ∀ i, comp (rep i)=i ∧ l (rep i)≠r (rep i))
    (hpath : ∀ x,l x≠r x → Relation.ReflTransGen (exclusiveEdge A l r) x (rep (comp x)))
    (hcomp : ∀ x y,A x y=true → l x≠r x → l y≠r y → comp x=comp y) :
    (I→Bool) ≃ legalRowFiber A l r where
  toFun s := ⟨(switchedLeft l r (s ∘ comp),switchedRight l r (s ∘ comp)),
    switch_rows_of_component A l r h0 comp s hcomp,
    fun x => switch_keeps_tip_sum l r (s ∘ comp) x⟩
  invFun p := orientationOf l p.1.1 ∘ rep
  left_inv := by
    intro s
    funext i
    change orientationOf l (switchedLeft l r (s ∘ comp)) (rep i)=s i
    obtain ⟨hri,hr⟩ := hrep i
    unfold orientationOf switchedLeft Function.comp
    rw [hri]
    cases hs : s i <;> cases hlr : l (rep i) <;> cases hrr : r (rep i) <;> simp_all
  right_inv := by
    intro p
    have hp := rows_reconstruct_of_shape l r p.1.1 p.1.2 p.2.2
    have hloc : ∀ x y,exclusiveEdge A l r x y →
      orientationOf l p.1.1 x=orientationOf l p.1.1 y := by
      intro x y he
      have hnew : rowOK A (switchedLeft l r (orientationOf l p.1.1))
            (switchedRight l r (orientationOf l p.1.1)) := by rw [hp.1,hp.2]; exact p.2.1
      exact (switch_rows_local_iff A l r _ h0).mp hnew x y he.1 he.2.1 he.2.2
    have he (x : V) (hx : l x≠r x) :
      orientationOf l p.1.1 x=orientationOf l p.1.1 (rep (comp x)) :=
      orientation_constant_on_path A l r _ hloc (hpath x hx)
    apply Subtype.ext
    apply Prod.ext
    · funext x
      change switchedLeft l r ((orientationOf l p.1.1 ∘ rep) ∘ comp) x=p.1.1 x
      rw [←congrFun hp.1 x]
      unfold switchedLeft Function.comp
      by_cases hx : l x=r x
      · simp [hx]
      · rw [he _ hx]
    · funext x
      change switchedRight l r ((orientationOf l p.1.1 ∘ rep) ∘ comp) x=p.1.2 x
      rw [←congrFun hp.2 x]
      unfold switchedRight Function.comp
      by_cases hx : l x=r x
      · simp [hx]
      · rw [he _ hx]

end JSP960.BookPrivateCavity.SameM
