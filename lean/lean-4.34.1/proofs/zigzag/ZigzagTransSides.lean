module

public import ZigzagTransLarge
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


def side (Z : Finset (Label n (c+1))) (W V : Block n) (P Q : Finset (Block n))
    (x f : ℕ) (η : ℝ) (σ : Equiv.Perm V) :=
  if cellOccupancy (crossCells V P Q σ) ≤ crossLimit x then
    oriented Z W V P (rename σ.symm Q) x f η
  else 2 * largeTerm P (rename σ.symm Q)

theorem side_nn (Z : Finset (Label n (c+1))) (W V : Block n)
    (P Q : Finset (Block n)) (x f : ℕ) (η : ℝ) (σ : Equiv.Perm V) :
    0 ≤ side Z W V P Q x f η σ := by unfold side oriented largeTerm; split <;> positivity

theorem side_inner (h : Wide n) (r : ShortTest n x c j η)
    (p : Placement V Q (sector Z V) (c+1) k) (sup : Supports Z V Q)
    (ht : 3*tolerance n ≤ 1/2) (hs : exp (-η) ≤ 1-3*tolerance n)
    (ho : overhead n (c+1) ≤ η) (ep : 0 < η)
    (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (room : 4*c*L ≤ x) (u : Equiv.Perm V → Prop)
    (sparse : ∀ σ, u σ → sparseSide V P Q c L σ) :
    (∑ σ ∈ sites Z V Q, siteMass Z Q σ * (if u σ then side Z W V P Q x f η σ else 0)) ≤
      exp (centered W V x f - score P V x f)*exp (4*η) + 4*η := by
  let S := (sites Z V Q).filter u
  let b := fun σ => cellOccupancy (crossCells V P Q σ) ≤ crossLimit x
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [← sum_filter_add_sum_filter_not S b]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (short_inner h r p sup ht hs ho hp hq (S.filter b)
      ((filter_subset _ _).trans (filter_subset _ _)) (fun _ hv => (mem_filter.mp hv).2))
    exact sum_congr rfl fun σ hσ => by rw [side,ite_eq_left (mem_filter.mp hσ).2]
  · have y := large_inner r sup ht ep hp hq room (S.filter (fun σ => ¬b σ))
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ hv => le_of_not_ge (mem_filter.mp hv).2)
      (fun _ hv => sparse _ (mem_filter.mp (mem_filter.mp hv).1).2)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (show (2:ℝ)*(2*η)=4*η by ring))
    rw [mul_sum]
    exact sum_congr rfl fun σ hσ => by rw [side,ite_eq_right (mem_filter.mp hσ).2,mul_left_comm]

set_option maxHeartbeats 800000 in
theorem side_sum (h : Wide n) (r : ShortTest n x c j η)
    (p : Placement V Q (sector Z V) (c+1) k)
    (sp : Supports Z W P) (sq : Supports Z V Q)
    (ht : 3*tolerance n ≤ 1/2) (hs : exp (-η) ≤ 1-3*tolerance n)
    (ho : overhead n (c+1) ≤ η) (ep : 0 < η)
    (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (paid : PaidScore Z W V P x f η)
    (room : 4*c*L ≤ x) (u : Equiv.Perm W → Equiv.Perm V → Prop)
    (sparse : ∀ σ τ, u σ τ → sparseSide V (rename σ.symm P) Q c L τ) :
    (∑ σ ∈ sites Z W P, siteMass Z P σ * ∑ τ ∈ sites Z V Q, siteMass Z Q τ *
      (if u σ τ then side Z W V (rename σ.symm P) Q x f η τ else 0)) ≤ exp (6*η)+4*η := by
  have bound (σ : Equiv.Perm W) := side_inner h r p sq ht hs ho ep (hp.moved σ.symm) hq room (u σ) (sparse σ)
  refine (sum_le_sum (s := sites Z W P) fun σ _ => mul_le_mul_of_nonneg_left (bound σ)
    (siteMass_nn Z P σ)).trans ?_
  simp only [mul_add,← mul_assoc _ _ (exp (4*η)),sum_add_distrib,← sum_mul,sp.prob ht,one_mul]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_right paid (exp_pos _).le) ?_) le_rfl
  rw [← exp_add,show 2*η+4*η = 6*η by ring]
#print axioms side_sum

end Response.Zigzag.Replica.FibreRepair.Transition
end
