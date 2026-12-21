module

public import ZigzagTransCharges
public import ZigzagLowTailWindow
public import ZigzagProfileAdmissible
@[expose] public section

/-! The scale of the overlap cutoff and the unweighted tail bound.
The exponent 0.445 leaves room above the total hole cutoff. -/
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


def crossLimit (x : ℕ) := ⌊(x:ℝ)^(0.445:ℝ)⌋₊

def costLarge (n : ℕ) := (n:ℝ)^(0.35:ℝ) + (n:ℝ)^(0.4:ℝ)

structure ShortTest (n x c j : ℕ) (η : ℝ) : Prop where
  size : 3 ≤ c
  room : c < x
  volume : x ≤ n
  fits : 2*crossLimit x ≤ x
  small : (crossLimit x:ℝ) ≤ (n:ℝ)^(0.45:ℝ)
  bulked : highCharge x c x ≤ bulk x c
  err : (crossLimit x:ℝ)^2/x + chargeError x c ≤ η
  tail : ∀ (V W : Block n) (P Q : Finset (Block n)) (f L : ℕ),
    OnResidue P W x c j f → OnResidue Q V x c j f → 4*c*L ≤ x →
    ∀ (Ω : Finset (Equiv.Perm V)), (∀ σ ∈ Ω, crossLimit x ≤ cellOccupancy (crossCells V P Q σ)) →
      (∀ σ ∈ Ω, sparseSide V P Q c L σ) →
      exp (costLarge n) * (∑ σ ∈ Ω, (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card) ≤
        η * V.card.factorial

open Filter
variable {u a y t : ℕ → ℕ} {d : ℝ}

theorem bulk_rate (h : Peak y a d) :
    OrderAt y (fun i => bulk (y i) (a i)) (max (max (-1) (1-d)) (2-d)) := by
  let X := OrderAt.base h.large
  have G := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<64)).mul (h.small.nat 4) |>.div X
  have H := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (X.nat 2) |>.div (peak_expected_previous h)
  have u := (h.small.mul (G.add H h.large)).add ((X.nat 2).div h.amount) h.large
  convert u using 1 <;> first | rfl | (norm_num; ring_nf)

theorem high_bulk (h : Peak y a d) :
    ∀ᶠ i in atTop, highCharge (y i) (a i) (y i) ≤ bulk (y i) (a i) := by
  filter_upwards [peak_geometry h] with i hg
  obtain ⟨hx,hb,_,room,sq,boost⟩ := hg
  let B := 64*(a i:ℝ)^4/(y i:ℝ) + 2*(y i:ℝ)^2/expected (y i) (a i-1)
  have Bn : 0 ≤ B := by unfold B expected; positivity
  unfold highCharge bulk
  refine add_le_add ?_ le_rfl
  refine (sum_le_sum (g:=fun _ => B) fun j hj => ?_).trans ?_
  · have hJ := mem_Ico.mp hj
    exact scaledPlacementTerm_intermediate_le hx hb room sq boost hJ.1 hJ.2
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) Bn

#print axioms high_bulk

end Response.Zigzag.Replica.FibreRepair.Transition
end
