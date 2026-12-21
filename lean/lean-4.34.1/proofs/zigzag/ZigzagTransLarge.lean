module

public import ZigzagTransInner
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


def largeTerm (P Q : Finset (Block n)) :=
  (2:ℝ)^(internal P ∩ internal Q).card * exp ((n:ℝ)^(0.35:ℝ))

theorem large_point {σ : Equiv.Perm V} (hs : σ ∈ sites Z V Q)
    (P : Finset (Block n)) :
    weight (sector Z V) Q σ * largeTerm P (rename σ.symm Q) ≤
      exp (costLarge n) * (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card := by
  let m := (internal (rename σ.symm Q) ∩ sector Z V).card
  have e : (m:ℝ) ≤ (n:ℝ)^(0.4:ℝ) :=
    (Nat.cast_le.mpr (sites_good hs).1).trans (by
      unfold holeLimit
      rw [show (0.40:ℝ) = 0.4 by norm_num]
      exact Nat.floor_le (by positivity))
  have z : weight (sector Z V) Q σ ≤ exp ((n:ℝ)^(0.4:ℝ)) := by
    refine le_trans ?_ (exp_le_exp.mpr e)
    rw [show (m:ℝ) = m*(1:ℝ) by ring,exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
  refine (mul_le_mul_of_nonneg_right z (by unfold largeTerm; positivity)).trans_eq ?_
  rw [largeTerm,costLarge,exp_add]
  ring

theorem large_inner (r : ShortTest n x c j η) (sup : Supports Z V Q)
    (ht : 3*tolerance n ≤ 1/2) (ep : 0 < η)
    (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (room : 4*c*L ≤ x) (Ω : Finset (Equiv.Perm V)) (sub : Ω ⊆ sites Z V Q)
    (occ : ∀ σ ∈ Ω, crossLimit x ≤ cellOccupancy (crossCells V P Q σ))
    (sparse : ∀ σ ∈ Ω, sparseSide V P Q c L σ) :
    (∑ σ ∈ Ω, siteMass Z Q σ * largeTerm P (rename σ.symm Q)) ≤ 2*η := by
  have y := r.tail V W P Q f L hp hq room Ω occ sparse
  have ge : 1 ≤ exp (mean V Q (sector Z V)) := by
    apply one_le_exp_iff.mpr
    unfold mean markOdds
    positivity
  have low : (V.card.factorial:ℝ) ≤ 2*keptMass Z V Q (sector Z V) := by
    have h : (V.card.factorial:ℝ) ≤ totalMass V Q (sector Z V) :=
      le_mul_of_one_le_right (by positivity) ge
    have e := (mul_le_mul_of_nonneg_right
      (show 1/2 ≤ 1-3*tolerance n by linarith) (total_pos V Q (sector Z V)).le).trans sup
    linarith only [h,e]
  rw [site_eval,div_le_iff₀ (sup.positive ht)]
  refine (sum_le_sum fun σ h => large_point (sub h) P).trans ?_
  rw [← mul_sum]
  exact y.trans ((mul_le_mul_of_nonneg_left low ep.le).trans_eq (by ring))

#print axioms large_inner

end Response.Zigzag.Replica.FibreRepair.Transition
end
