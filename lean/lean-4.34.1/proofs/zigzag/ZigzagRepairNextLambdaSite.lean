module

public import ZigzagRepairNextLambda
@[expose] public section

/-! Summing the long kernel at fixed outer placement over the
actual retained law of the inner placement. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Transition
open Witness
variable {V U : Block n} {P Q : Finset (Block n)} {G : Graph n}
  {g m c K : ℕ} {room : Block n → Prop} {upper : Bool} {D : ℝ}

set_option maxHeartbeats 800000 in
theorem long_site (Z : Finset (Label n (c+1))) (P Q : Finset (Block n)) (U V : Block n)
    (_hQ : Q ∈ parts V (c+1) k) (ht : 3*tolerance n ≤ 1/2)
    (hd : Discrepancy Z V Q) (hs : Supports Z V Q)
    (p : Shape P c g) (q : Shape Q c g) (w : SlotScale c m D)
    (pr : Profile P c upper) (wide : Witness.Wide c (points P))
    (pv : ∀ A ∈ P, A ⊆ U) (qv : ∀ A ∈ Q, A ⊆ V)
    (su : U.card = points P) (sv : V.card = points P)
    (eq : ∀ i, (classes P i).card = (classes Q i).card)
    (Λ : Equiv.Perm V → Prop) (ok : ∀ τ, Λ τ → Separated P (rename τ.symm Q) m D)
    (large : ∀ τ, Λ τ → (points P:ℝ) ≤ 16*c*(Witness.shared P (rename τ.symm Q)).card)
    (F : Equiv.Perm V → ℝ)
    (bound : ∀ τ ∈ sites Z V Q, Λ τ → F τ ≤
      (2:ℝ)^((internal P ∩ internal (rename τ.symm Q)) \ Zigzag.holes Z).card *
        exp ((internal Q).card*Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ))) :
    (∑ τ ∈ sites Z V Q, siteMass Z Q τ * (if Λ τ then F τ else 0)) ≤
      2*exp (2*(n:ℝ)^(0.21:ℝ))*largeBound P c (holeLimit n) D (U \ V).card := by
  let H := sector Z V
  let T := exp ((internal Q).card*Uniform.intensity n (c+1) + (n:ℝ)^(0.21:ℝ))
  let K := keptMass Z V Q H
  let Ω := (sites Z V Q).filter Λ
  let B := largeBound P c (holeLimit n) D (U \ V).card
  let f (τ : Equiv.Perm V) := (2:ℝ)^(internal (rename τ.symm Q)).card /
    2^(internal (rename τ.symm Q) \ (internal P ∪ H)).card
  have kp : 0 < K := hs.positive ht
  have tp : 0 < T := exp_pos _
  have bp : 0 ≤ B := mul_nonneg (by positivity) (longFactor_pos _ _ _ _).le
  have full : (∑ τ ∈ Ω, f τ) ≤ V.card.factorial * B :=
    conditional_sum p q w pr wide pv qv su sv eq Ω
      (fun τ h => ok τ (mem_filter.mp h).2) (fun τ h => large τ (mem_filter.mp h).2)
      (fun _ h => (sites_good (mem_filter.mp h).1).2)
      (fun _ h => (sites_good (mem_filter.mp h).1).1)
  have per (τ : Equiv.Perm V) (hτ : τ ∈ Ω) : siteMass Z Q τ * F τ ≤ T/K * f τ := by
    obtain ⟨ht,hΛ⟩ := mem_filter.mp hτ
    have h := mul_le_mul_of_nonneg_left (bound τ ht hΛ) (siteMass_nn Z Q τ)
    have r : weight H Q τ *
        (2:ℝ)^((internal P ∩ internal (rename τ.symm Q)) \ Zigzag.holes Z).card ≤ f τ :=
      hole_free_ratio Z _ _ V
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left r (div_nonneg tp.le kp.le)))
    unfold siteMass
    unfold T K H
    exact le_of_eq (by ring)
  simp only [mul_ite,mul_zero,←sum_filter]
  refine (sum_le_sum per).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left full (div_nonneg tp.le kp.le)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (site_price ht hd hs) bp

#print axioms long_site
end Transition

end Response.Zigzag.Replica.FibreRepair
