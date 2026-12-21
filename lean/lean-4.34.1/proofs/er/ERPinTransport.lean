module

public import ERPinEnlarge
public import Response.SATGraph.SideLaw
@[expose] public section

/-! Address transport for actual colour queries. Every old answer
survives insertion, even when its socket number changes. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical

variable {A S T J Z : Type} [Fintype A] [Fintype S] [Fintype T] [Fintype J]
    [Nonempty S] [Nonempty T] [Nonempty A] {t : ℕ}

def answerAt (w : S → A) (a : S × A) := (a,decide (w a.1 = a.2))

def pinDraw (w : S → A) (t : ℕ) :=
  iid (push (uniform (S × A)) (answerAt w)) (Fin t)

theorem pinDraw_eq (w : Z → S → A) (z : Z) (t : ℕ) :
    pins (uniform (S × A)) (Tables.colour w) t z = pinDraw (w z) t := by
  let f (i : S × A) (x : Z) := decide (w x i.1 = i.2)
  have he : Tables.colour w = (fun i => truth (f i)) := by
    funext i
    simp [Tables.colour,truth,f]
  rw [pins,he,ask_truth]
  rfl

def pinMove (e : S ⊕ J ≃ T) (x : (S × A) × Bool) : (T × A) × Bool :=
  ((e (.inl x.1.1),x.1.2),x.2)

theorem pin_transport (e : S ⊕ J ≃ T) (w : S → A) (v : T → A)
    (same : ∀ s, v (e (.inl s)) = w s) {D : ℝ} (pos : 0 ≤ D)
    (F : Window.Transcript (T × A) t → ℝ)
    (short : ∀ x y, F x ≤ F y + recordCost D x y) :
    avg (pinDraw w t) (fun u => F (pinMove e ∘ u)) ≤ avg (pinDraw v t) F +
      t*((Fintype.card J:ℝ)*D / Fintype.card T) := by
  let E : (S × A) ⊕ (J × A) ≃ T × A :=
    (Equiv.sumProdDistrib S J A).symm.trans (Equiv.prodCongr e (Equiv.refl A))
  have ok : ∀ x : S × A, answerAt v (E (.inl x)) = pinMove e (answerAt w x) := by
    rintro ⟨s,a⟩
    change ((e (.inl s),a),decide (v (e (.inl s)) = a)) = _
    rw [same]
    rfl
  have cmp := enlarge_records E (pinMove e ∘ answerAt w) (answerAt v) ok pos F short
  have card : (Fintype.card (J × A):ℝ)*D / Fintype.card (T × A) =
      (Fintype.card J:ℝ)*D / Fintype.card T := by
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [card] at cmp
  unfold pinDraw
  have ee : push (push (uniform (S × A)) (answerAt w)) (pinMove e) =
      push (uniform (S × A)) (pinMove e ∘ answerAt w) := by
    apply law_ext
    intro g
    simp only [avg_push,Function.comp_apply]
  rw [← avg_push _ (fun u => pinMove e ∘ u) F,push_iid,ee]
  exact cmp

#print axioms pin_transport
end Response.ERLower
