module

public import ZigzagTransCharges
public import ZigzagTransRetain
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

variable {Q : Finset (Block n)} {x f j c L : ℕ} {W : Block n}

theorem sparse_factor {I J X : Type} (V : Finset X)
    (A : Finset (CellWitness I J X)) {K : ℕ}
    (hx : 0 < V.card) (hK : 2*K ≤ V.card) (small : cellOccupancy A ≤ K) :
    ((V.card-cellOccupancy A).factorial:ℝ)/(V.card.factorial:ℝ) ≤
      exp ((K:ℝ)^2/V.card)*(∏ c ∈ A, ((V.card:ℝ)⁻¹)^(cellVertices c).card) := by
  let d := fun c : CellWitness I J X => ((V.card:ℝ)⁻¹)^(cellVertices c).card
  let x := V.card
  let z := cellOccupancy A
  let r := (K:ℝ)/x
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have rz : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) xp.le
  have za : z ≤ K := small
  have zz : z ≤ x := by omega
  have zh : 2*z ≤ x := (Nat.mul_le_mul_left _ za).trans hK
  have zR : (z:ℝ) ≤ (x:ℝ)*r := by
    unfold r
    rw [mul_comm (x:ℝ),div_mul_cancel₀ _ xp.ne']
    exact_mod_cast za
  have fac : ((x-z).factorial:ℝ)*(x.descFactorial z:ℝ) = x.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial zz
  have nn : 0 < (x.descFactorial z:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr zz
  have den := Slots.small_factor hx zh zR
  change ((x-z).factorial:ℝ)/(x.factorial:ℝ) ≤ exp ((K:ℝ)^2/x)*(∏ c ∈ A, d c)
  have p : (∏ c ∈ A, d c) = ((x:ℝ)⁻¹)^z := by unfold d z cellOccupancy; rw [prod_pow_eq_pow_sum]
  rw [p,← fac,div_mul_cancel_left₀ (by positivity)]
  calc
    _ ≤ (((x:ℝ)*exp (-r))^z)⁻¹ := inv_anti₀ (by positivity) den
    _ = exp (z*r)*((x:ℝ)⁻¹)^z := by rw [mul_pow,← exp_natCast_mul,mul_inv,← exp_neg]; ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr za) rz).trans_eq ?_
      unfold r
      ring


set_option maxHeartbeats 1100000 in
theorem weighted_common (h : Wide n) (p : Placement V Q H (c+1) k)
    (hp : OnResidue P W x c j f) (hq : OnResidue Q V x c j f)
    (hc : 3 ≤ c) (hx : c < x) (hg : highCharge x c x ≤ bulk x c)
    (hl : 2*L ≤ x) (s : (L:ℝ) ≤ (n:ℝ)^(0.45:ℝ))
    (Ω : Finset (Equiv.Perm V))
    (ha : ∀ σ ∈ Ω, admissible H (rename σ.symm Q) (holeLimit n))
    (small : ∀ σ ∈ Ω, cellOccupancy (crossCells V P Q σ) ≤ L) :
    (∑ σ ∈ Ω, weight H Q σ * (2:ℝ)^((internal P ∩ internal (rename σ.symm Q)) \ H).card) ≤
      exp (localT x f * (internal P ∩ inside V).card + ((L:ℝ)^2/x + chargeError x c + overhead n (c+1))) *
        totalMass V Q H := by
  let A := restrictRows V P
  let r := fun i : A => i.val
  let q := fun j : Q => j.val
  let d := fun i : CellWitness A Q (Fin n) => ((V.card:ℝ)⁻¹)^(cellVertices i).card
  have hr : Pairwise fun i j => Disjoint (r i) (r j) :=
    fun i j ne => restrictRows_disjoint V P hp.dis i.property j.property (fun e => ne (Subtype.ext e))
  have vx := hq.size
  have a := selected_assignment V r q hr (separate_columns p.part)
    (freeActivity H) overlapWeight d (freeActivity_nn H)
    (fun _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (fun _ => by unfold d; positivity)
    Ω (slotCells V A Q) (fun _ _ => filter_subset _ _) (weight H Q)
    (fun _ => by unfold weight; positivity) (exp_pos ((L:ℝ)^2/V.card)).le
    (exp_pos (mean V Q H+overhead n (c+1))).le
    (fun σ hs B sub => sparse_factor V B (by omega) (by omega)
      ((cellOccupancy_mono sub).trans (small σ hs)))
    (fun _ _ _ _ τ => cell_places h p hr Ω ha
      (fun σ hs => (Nat.cast_le.mpr (small σ hs)).trans s) τ)
  rw [cellWeightedAverage,div_le_iff₀ (by positivity)] at a
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (common_le p.part P H σ)
    (show 0 ≤ weight H Q σ by unfold weight; positivity)).trans (a.trans ?_)
  rw [totalMass,mul_comm (V.card.factorial:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← exp_add,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have z := total_error hp hq hc hx hg
  change _ + ((∑ i ∈ slotCells V A Q, activity V A Q i) + columnLoss V A Q) ≤ _
  rw [vx]
  unfold A
  linarith only [z]

#print axioms weighted_common

end Response.Zigzag.Replica.FibreRepair.Transition
end
