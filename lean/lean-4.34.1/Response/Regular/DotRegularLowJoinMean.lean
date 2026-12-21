module

public import Response.Regular.DotRegularLowMixture
@[expose] public section

noncomputable section
open Finset Equiv
open scoped Classical
namespace Response.Regular.LowDegree
attribute [local irreducible] Finset.univ

theorem average_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ≃ X) (f : X → ℝ) :
    (∑ x, f x)/(Fintype.card X:ℝ) = (∑ y, f (e y))/(Fintype.card Y:ℝ) := by
  rw [Equiv.sum_comp e f,Fintype.card_congr e]

/-- Each physical fixed-layout conditional law is exactly two independent
uniform pairings after splitting the actual red and blue sockets. -/
theorem conditionalLayout_join_mean {D n : ℕ} (a : Layout D n) (hD : 2 < D)
    (E : (Sockets D n → Sockets D n) → Prop) :
    conditionalLayoutMass a (fun f => E f.val) =
      (∑ R : Pairing (Fin n × Fin (D-2)), ∑ B : Pairing (Fin n × Bool),
        if E (joinedRaw a R B) then (1:ℝ) else 0) /
        ((Fintype.card (Pairing (Fin n × Fin (D-2))) : ℝ) *
          (Fintype.card (Pairing (Fin n × Bool)) : ℝ)) := by
  let e := (redBluePairing a hD).symm
  let F (x : CompatibleLayout a) := if E x.val.val then (1:ℝ) else 0
  unfold conditionalLayoutMass
  calc
    _ = (∑ y, F (e y))/(Fintype.card (Pairing (Fin n × Fin (D-2)) × Pairing (Fin n × Bool)):ℝ) :=
      average_equiv e F
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
      simp only [F,e,redBlue_inverse_join]

#print axioms conditionalLayout_join_mean
end Response.Regular.LowDegree