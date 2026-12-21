module

public import ZigzagCellExposure
@[expose] public section

/-! Small-occupancy and tail bounds for actual cell placements. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

omit [Fintype I] [Fintype J] [DecidableEq X] in
theorem cellOccupancy_mono {A B : Finset (CellWitness I J X)} (h : A ⊆ B) :
    cellOccupancy A ≤ cellOccupancy B := by
  unfold cellOccupancy
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem cellAverage_small_occupancy (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (hx : 0 < V.card) (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, activeCells V row column σ ⊆ C)
    {K : ℕ} (hK : 2*K ≤ V.card) (occ : ∀ σ ∈ Ω, cellOccupancy (activeCells V row column σ) ≤ K) :
    cellAverage V row column w Ω ≤ exp ((K:ℝ)^2/V.card)*exp (∑ c ∈ C, cellActivity V column w c) := by
  let d (c : CellWitness I J X) := ((V.card:ℝ)⁻¹)^(cellVertices c).card
  refine cellAverage_assignment_bound V row column rdis cdis w d wn (fun _ => by unfold d; positivity)
    Ω C sub (exp_pos _).le ?_
  intro σ hs A subA
  let x := V.card
  let z := cellOccupancy A
  let r := (K:ℝ)/x
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have rz : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) xp.le
  have za : z ≤ K := (cellOccupancy_mono subA).trans (occ σ hs)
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

def overlapWeight (c : CellWitness I J X) : ℝ := (2:ℝ)^((cellVertices c).card.choose 2)-1

def cellPairCount (A : Finset (CellWitness I J X)) : ℕ := ∑ c ∈ A, (cellVertices c).card.choose 2

theorem cellWeight_overlap (V : Finset X) (row : I → Finset X) (column : J → Finset X) (σ : Equiv.Perm V) :
    cellWeight V row column overlapWeight σ =
      (2:ℝ)^(cellPairCount (activeCells V row column σ)) := by
  unfold cellWeight overlapWeight cellPairCount
  simp only [add_comm (1:ℝ),sub_add_cancel,prod_pow_eq_pow_sum]

def occupancyChargedWeight (w : CellWitness I J X → ℝ) (a : ℝ) (c : CellWitness I J X) : ℝ :=
  exp (a*(cellVertices c).card)*(1+w c)-1

omit [Fintype I] [Fintype J] [DecidableEq X] in
theorem occupancyChargedWeight_nonneg (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    {a : ℝ} (an : 0 ≤ a) (c : CellWitness I J X) :
    0 ≤ occupancyChargedWeight w a c := by
  unfold occupancyChargedWeight
  rw [sub_nonneg]
  exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (by linarith [wn c])

theorem cellAverage_occupancy_tail (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (w : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c)
    (Ω : Finset (Equiv.Perm V)) {a : ℝ} (an : 0 ≤ a) (K : ℕ) :
    cellAverage V row column w (Ω.filter (fun σ => K ≤ cellOccupancy (activeCells V row column σ))) ≤
      exp (-a*K)*cellAverage V row column (occupancyChargedWeight w a) Ω := by
  have eq (σ : Equiv.Perm V) : cellWeight V row column (occupancyChargedWeight w a) σ =
      exp (a*cellOccupancy (activeCells V row column σ))*cellWeight V row column w σ := by
    unfold cellWeight occupancyChargedWeight cellOccupancy
    simp only [add_comm (1:ℝ),sub_add_cancel,prod_mul_distrib,← exp_sum,← mul_sum,Nat.cast_sum]
  have nn (σ : Equiv.Perm V) : 0 ≤ cellWeight V row column w σ :=
    prod_nonneg fun c _ => by linarith [wn c]
  unfold cellAverage
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sum_le_sum (g:=fun σ => exp (-a*K)*cellWeight V row column (occupancyChargedWeight w a) σ) (fun σ h => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun σ _ _ => by rw [eq]; positivity [nn σ]))
  have hc := (mem_filter.mp h).2
  rw [eq,← mul_assoc,← exp_add]
  have mp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc : (K:ℝ) ≤ cellOccupancy (activeCells V row column σ)) an
  exact le_mul_of_one_le_left (nn σ) (one_le_exp_iff.mpr (by linarith only [mp]))

end Response.Zigzag.Replica.FibreRepair
