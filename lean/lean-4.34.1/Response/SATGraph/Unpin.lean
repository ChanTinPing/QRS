module

public import Response.SATGraph.ConditionBill
public import Response.ERLower.CutHole
@[expose] public section

/-!
# From a real sampled hole to a smaller graph and a fresh offer

First condition on the nominated port being a hole. Only **after**
this restriction estimate the probability that one of the other
ports is not matched externally. The latter error is not divided by
the small probability of the nominated hole.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Pairing.Fresh
open Fintype Sum Response.ERLower

variable {A S J : Type} [Fintype A] [Fintype S] [Fintype J]
    {rev : A → A} {w : S → A} {v : J → A} {k : A → ℕ}

section
variable (a : A) [Nonempty (Pool rev w k)]
    [Nonempty (Pool rev (Sum.elim w (fun _ : Unit => a)) (pinnedStock k (fun _ : Unit => a)))]

private theorem event_uniform {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (H : X → Prop) [Nonempty {x // H x}] (F : X → ℝ) (G : Y → ℝ)
    (e : {x // H x} ≃ Y) (d : ∀ x : {x // H x}, F x.val = G (e x)) :
    avg (uniform {x // H x}) (fun x => F x.val) = avg (uniform Y) G := by
  unfold avg
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [uniform,card_congr e,d]

theorem hold_free (hr : Function.Involutive rev)
    (f : Pairing rev (Sum.elim w (fun _ : Unit => a)) → ℝ) :
    avg (uniform (Pool rev (Sum.elim w (fun _ : Unit => a))
      (pinnedStock k (fun _ : Unit => a))))
      (fun P => if P.val.Hole (inr ()) then f P.val else 0) =
      ((pinnedStock k (fun _ : Unit => a) a:ℝ) /
        card {j // Sum.elim w (fun _ : Unit => a) j = a}) *
      avg (uniform (Pool rev w k)) (fun P => f (appendHoles P.val (fun _ : Unit => a))) := by
  let h := fun _ : Unit => a
  let Q := Pool rev (Sum.elim w h) (pinnedStock k h)
  let H (P : Q) := ∀ i : Unit, P.val.Hole (inr i)
  let E : {P : Q // H P} ≃ Pool rev w k := deletePinned k
  let : Nonempty {P : Q // H P} := ⟨E.symm (Classical.choice inferInstance)⟩
  have eq (P : Q) : P.val.Hole (inr ()) = H P :=
    propext ⟨fun e i => by cases i; exact e,fun e => e ()⟩
  have a₁ : avg (uniform Q) (fun P => if H P then (1:ℝ) else 0) =
      (pinnedStock k h a:ℝ) / card {j // Sum.elim w h j = a} := by
    have e := one_hole_probability (w:=Sum.elim w h)
      (k:=pinnedStock k h) hr (inr ())
    simp only [eq] at e
    exact e
  simp only [eq]
  change avg (uniform Q) (fun P => if H P then f P.val else 0) = _
  have eq₁ := uniform_keep H (fun P => f P.val)
  refine Eq.trans ?_ (eq₁.trans (congrArg₂ (· * ·) (Eq.trans ?_ a₁) ?_))
  · apply congrArg (avg (uniform Q))
    funext P
    by_cases hh : H P <;> simp [hh]
  · apply congrArg (avg (uniform Q))
    funext P
    by_cases hh : H P <;> simp [hh]
  exact event_uniform H (fun P => f P.val) (fun P => f (appendHoles P.val h)) E
    (fun P => congrArg f (appendHoles_of_cut P.val.val P.property).symm)

end

theorem attach_test (hr : Function.Involutive rev)
    [Nonempty (Pool rev w (fun a => demand rev v a + k a))]
    [Nonempty (Pool rev (Sum.elim w v) k)]
    {r : ℝ} (h₁ : ∀ j, (k (v j):ℝ) + card J ≤
      Fintype.card {y // Sum.elim w v y = v j} * r)
    (f : Pairing rev (Sum.elim w v) → ℝ) (hf : ∀ P, |f P| ≤ 1) :
    |avg (uniform (Pool rev (Sum.elim w v) k)) (fun P => f P.val) -
      avg (uniform (Pool rev w (fun a => demand rev v a + k a))) (fun P =>
        avg (uniform (Attachment P.val v)) (fun c => f (P.val.attach c hr)))| ≤ 2*(card J * r) := by
  have ha : Nonempty (After rev w v k) := by
    obtain ⟨P⟩ := ‹Nonempty (Pool rev w (fun a => demand rev v a + k a))›
    exact ⟨poolEquiv hr w v k ⟨P,Classical.choice (attachable P)⟩⟩
  let E := equivAfter (w := w) (rev := rev) (k := k) v
  let H (P : Pool rev (Sum.elim w v) k) := outward (marks S J) P.val
  let : Nonempty {P // H P} := ⟨E (Classical.choice ha)⟩
  have he : avg (uniform {P // H P}) (fun P => f P.val.val) =
      avg (uniform (After rev w v k)) (fun P => f P.val) := by
    symm
    unfold avg
    refine Fintype.sum_equiv E _ _ (fun P => ?_)
    simp only [uniform,card_congr E]
    rfl
  have hs (x : S ⊕ J) (hx : x ∈ marks S J) :
      (k (Sum.elim w v x):ℝ) + (marks S J).card ≤
        Fintype.card {y // Sum.elim w v y = Sum.elim w v x} * r := by
    cases x with
    | inl i => exact False.elim (marks_out i hx)
    | inr j =>
      rw [marks_size]
      exact h₁ j
  rw [uniform_external hr] at he
  have d := uniform_drop H (fun P => f P.val) (fun P => hf _)
  rw [he] at d
  refine d.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [marks_size] using outward_error hr (marks S J) hs

theorem cut_one (hr : Function.Involutive rev)
    (a : A)
    [Nonempty (Pool rev w (fun a => demand rev v a + k a))]
    [Nonempty (Pool rev (Sum.elim w v) k)]
    [Nonempty (Pool rev (Sum.elim (Sum.elim w v) (fun _ : Unit => a))
      (pinnedStock k (fun _ : Unit => a)))]
    {r : ℝ} (h₁ : ∀ j, (k (v j):ℝ) + card J ≤
      Fintype.card {y // Sum.elim w v y = v j} * r)
    (γ : ℝ) {η : ℝ} (hγ : |γ * ((pinnedStock k (fun _ : Unit => a) a:ℝ) /
      card {j // Sum.elim (Sum.elim w v) (fun _ : Unit => a) j = a}) - 1| ≤ η)
    (f : Pairing rev (Sum.elim (Sum.elim w v) (fun _ : Unit => a)) → ℝ)
    (hf : ∀ P, |f P| ≤ 1) :
    |γ * avg (uniform (Pool rev (Sum.elim (Sum.elim w v) (fun _ : Unit => a))
      (pinnedStock k (fun _ : Unit => a)))) (fun P =>
        if P.val.Hole (inr ()) then f P.val else 0) -
      avg (uniform (Pool rev w (fun a => demand rev v a + k a))) (fun P =>
        avg (uniform (Attachment P.val v)) (fun c =>
          f (appendHoles (P.val.attach c hr) (fun _ : Unit => a))))| ≤
      η + 2*(card J * r) := by
  rw [hold_free a hr, ← mul_assoc]
  let F := fun P : Pairing rev (Sum.elim w v) => f (appendHoles P (fun _ : Unit => a))
  have hs := attach_test hr h₁ F (fun _ => hf _)
  refine (abs_sub_le _ (avg (uniform (Pool rev (Sum.elim w v) k)) (fun P => F P.val)) _).trans ?_
  refine add_le_add ?_ hs
  rw [← sub_one_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_avg_bound _ (fun _ => hf _))).trans hγ

end Pairing.Fresh

end Response.SATGraph
