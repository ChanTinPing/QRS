module

public import Response.SATGraph.Supply
public import Response.ER.Peel
@[expose] public section

/-!
# Uniform disintegration of the external matching

Deleting the new sockets from a uniformly random restricted matching
leaves a uniform matching at the *corrected* stock. Given that matching,
the attachment is uniform on compatible injections. The calculation is
exact and allows any function of both the cut and the attached graph.
-/

open scoped Classical
open Fintype Response.ER.Probe
noncomputable section
namespace Response.SATGraph

/-- A constant-size family of fibres must first be identified by a
bijection.  No representatives of orbits are sampled in this lemma. -/
theorem uniform_sigma {X Z : Type} {Y : X → Type}
    [Fintype X] [∀ x, Fintype (Y x)] [Fintype Z]
    [Nonempty X] [∀ x, Nonempty (Y x)] [Nonempty Z]
    (e : (Σ x, Y x) ≃ Z) {c : ℕ} (h : ∀ x, card (Y x) = c) (f : Z → ℝ) :
    avg (uniform Z) f =
      avg (uniform X) (fun x => avg (uniform (Y x)) (fun y => f (e ⟨x,y⟩))) := by
  have hz : card Z = card X * c := by
    rw [← card_congr e, card_sigma]
    simp only [h, Finset.sum_const, Finset.card_univ]
    rfl
  unfold avg
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [uniform, hz, h, Nat.cast_mul, mul_inv_rev, mul_assoc]
  ring

/-- A transitive or equal-fibre map takes the uniform law to the uniform
law. The fibre size need not be evaluated to use this. -/
theorem uniform_image {X Z : Type} [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (g : X → Z)
    (h : ∀ z z' : Z, card {x // g x = z} = card {x // g x = z'}) (f : Z → ℝ) :
    avg (uniform X) (fun x => f (g x)) = avg (uniform Z) f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let Y := fun z => {y // g y = z}
  have : ∀ z, Nonempty (Y z) := by
    intro z
    apply card_pos_iff.mp
    rw [show card (Y z) = card (Y (g x)) from h z (g x)]
    exact card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
  let e : (Σ z, Y z) ≃ X := Equiv.sigmaFiberEquiv g
  rw [uniform_sigma e (fun z => h z (g x))]
  apply congrArg (avg (uniform Z))
  funext z
  have hi (y : Y z) : f (g (e ⟨z,y⟩)) = f z := congrArg f y.property
  simp only [hi, avg_const]

namespace Pairing

variable {S A J : Type} [Fintype S] [Fintype A] [Fintype J]
variable {w : S → A} {rev : A → A} {v : J → A} {k : A → ℕ}

instance attachable (P : Pool rev w (fun s => demand rev v s + k s)) :
    Nonempty (Attachment P.val v) :=
  (P.val.has_attachment _).2 fun s => by rw [P.property]; exact Nat.le_add_right _ _

theorem uniform_external (hr : Function.Involutive rev)
    [Nonempty (Pool rev w (fun s => demand rev v s + k s))]
    [Nonempty (After rev w v k)] (f : After rev w v k → ℝ) :
    avg (uniform (After rev w v k)) f =
    avg (uniform (Pool rev w (fun s => demand rev v s + k s)))
      (fun P => avg (uniform (Attachment P.val v))
        (fun a => f (poolEquiv hr w v k ⟨P,a⟩))) :=
  uniform_sigma (poolEquiv hr w v k) (fun P => card_fibre P) f

end Pairing
end Response.SATGraph
