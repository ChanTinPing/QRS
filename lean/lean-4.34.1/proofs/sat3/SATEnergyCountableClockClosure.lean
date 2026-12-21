module

public import SATEnergyFirstRequest
public import Mathlib.Order.FixedPoints
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
@[expose] public section

/-!
# Countable one-round least closures from finite supporting paths

Once the previous rounds are frozen, a request can depend on the current
round through exactly one predecessor, as in the concrete clock operator.
The argument here has no finite-degree or finite-graph restriction.
Measurability of the actual current event follows from measurability of
the frozen seed and single-predecessor tests.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open MeasureTheory

variable {I : Type*}

def routeRound (Seed : I → Prop) (Follow : I → I → Prop) : (I → Prop) →o (I → Prop) where
  toFun old i := Seed i ∨ ∃ j, old j ∧ Follow j i
  monotone' := fun _ _ h _ H => H.elim Or.inl (fun ⟨j,hj,hf⟩ => Or.inr ⟨j,h j hj,hf⟩)

def pathSupports (Seed : I → Prop) (Follow : I → I → Prop) : ℕ → I → Prop
  | 0,_ => False
  | d+1,i => Seed i ∨ ∃ j, pathSupports Seed Follow d j ∧ Follow j i

theorem leastRound_has_path (Seed : I → Prop) (Follow : I → I → Prop) (i : I) :
    OrderHom.lfp (routeRound Seed Follow) i ↔ ∃ d,pathSupports Seed Follow d i := by
  let O := routeRound Seed Follow
  let R := fun j => ∃ d,pathSupports Seed Follow d j
  have hR : O R ≤ R := by
    intro j hj
    rcases hj with hs|⟨k,⟨d,hd⟩,hfollow⟩
    · exact ⟨1,Or.inl hs⟩
    · exact ⟨d+1,Or.inr ⟨k,hd,hfollow⟩⟩
  refine ⟨OrderHom.lfp_le O hR i,?_⟩
  have hB : ∀ d,pathSupports Seed Follow d ≤ OrderHom.lfp O := by
    intro d
    induction d with
    | zero => exact bot_le
    | succ d ih =>
      change O (pathSupports Seed Follow d) ≤ OrderHom.lfp O
      rw [← OrderHom.map_lfp O]
      exact O.monotone ih
  rintro ⟨d,hd⟩
  exact hB d i hd

variable {Ω : Type*} [MeasurableSpace Ω] [Countable I]
variable (seed : Ω → I → Prop) (follow : Ω → I → I → Prop)

theorem pathSupports_measurable (hseed : ∀ i,Measurable (fun w => seed w i))
    (hfollow : ∀ j i,Measurable (fun w => follow w j i)) (d : ℕ) (i : I) :
    Measurable (fun w => pathSupports (seed w) (follow w) d i) := by
  induction d generalizing i with
  | zero => exact measurable_const
  | succ d ih =>
    change Measurable (fun w => seed w i ∨ ∃ j,pathSupports (seed w) (follow w) d j ∧ follow w j i)
    exact (hseed i).or (Measurable.exists (fun j => (ih j).and (hfollow j i)))

theorem leastRound_measurable (hseed : ∀ i,Measurable (fun w => seed w i))
    (hfollow : ∀ j i,Measurable (fun w => follow w j i)) (i : I) :
    Measurable (fun w => OrderHom.lfp (routeRound (seed w) (follow w)) i) := by
  have he : (fun w => OrderHom.lfp (routeRound (seed w) (follow w)) i) =
      fun w => ∃ d,pathSupports (seed w) (follow w) d i :=
    funext (fun w => propext (leastRound_has_path (seed w) (follow w) i))
  rw [he]
  exact Measurable.exists (fun d => pathSupports_measurable seed follow hseed hfollow d i)

#print axioms leastRound_has_path
#print axioms leastRound_measurable
end Response.SATModel.EnergyBridge
