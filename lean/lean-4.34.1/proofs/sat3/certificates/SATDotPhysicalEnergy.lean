module

public import SATDotM30Energy
@[expose] public section

/-! A physical atom table pays the same true Gram energy regardless of its
number of atoms. The caller supplies only a checked integer upper ledger. -/
noncomputable section
namespace Response.SATSign.DotMoment.PhysicalEnergy
open Response.ER (UnitInterval)
open Response.SAT
open Real Finset MeasureTheory
open M30Energy (sqUnits sqUnits_lower)

variable {ι : Type}
variable (row : ι → ℕ×ℕ×ℕ)
variable (row_ok : ∀ j, (row j).1 < 10^14 ∧ (row j).2.1 ≤ 10^14 ∧ 0 < (row j).2.2)
def atom (j : ι) : Input :=
  (⟨((row j).1:ℝ)/10^14,
    ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast (row_ok j).1.le)⟩⟩,
   ⟨((row j).2.1:ℝ)/10^14,
    ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast (row_ok j).2.1)⟩⟩)
def mass (j : ι) : ℝ := ((row j).2.2:ℝ)/10^12
theorem atom_lt (j : ι) : (atom row row_ok j).1.val<1 :=
  (div_lt_one (by norm_num)).mpr (by exact_mod_cast (row_ok j).1)
include row_ok in
theorem mass_pos (j : ι) : 0<mass row j :=
  div_pos (by exact_mod_cast (row_ok j).2.2) (by norm_num)

def aq (i j : ι) := sqUnits ((row i).2.1 * (row j).2.1)
def bx (i j : ι) := sqUnits ((row i).1 * (row j).1)

theorem aq_lower (i j : ι) :
    (aq row i j:ℝ)/10^16 ≤ √(1-(atom row row_ok i).2.val*(atom row row_ok j).2.val) := by
  have h := sqUnits_lower (mul_le_mul' (row_ok i).2.1 (row_ok j).2.1)
  unfold aq atom
  rw [Nat.cast_mul] at h
  convert h using 2
  push_cast
  norm_num
  ring

theorem bx_lower (i j : ι) :
    (bx row i j:ℝ)/10^16 ≤ √(1-(atom row row_ok i).1.val*(atom row row_ok j).1.val) := by
  have h := sqUnits_lower (mul_le_mul' (row_ok i).1.le (row_ok j).1.le)
  unfold bx atom
  rw [Nat.cast_mul] at h
  convert h using 2
  push_cast
  norm_num
  ring


include row_ok in
theorem bx_pos (i j : ι) : 0 < bx row i j := by
  have hi := (row_ok i).1
  have hj := (row_ok j).1
  have hA := Nat.mul_le_mul_left (row i).1 hj.le
  have hB := Nat.mul_lt_mul_of_pos_right hi (by norm_num : 0 < (10:ℕ)^14)
  have hprod : (row i).1*(row j).1 < 100000000000000^2 := by
    simpa only [show (10:ℕ)^14=100000000000000 by norm_num,pow_two] using hA.trans_lt hB
  exact Nat.sqrt_pos.mpr (Nat.mul_pos (Nat.sub_pos_of_lt hprod) (by decide))

def pairNum (i j : ι) : ℤ :=
  (row i).2.2*(row j).2.2*(10000000000000000-(aq row i j:ℤ))^2*10^18

def pairDen (i j : ι) : ℤ := 2*10^24*10^16*(bx row i j:ℤ)

def pairPrice (i j : ι) : ℤ := ceilDiv (pairNum row i j) (pairDen row i j)

theorem probe_actual_cell (i j : ι) :
    mass row i*mass row j*kernel (atom row row_ok i) (atom row row_ok j) ≤
      (pairPrice row i j:ℝ)/10^18 := by
  let u := atom row row_ok i
  let v := atom row row_ok j
  let a := (aq row i j:ℝ)/10^16
  let b := (bx row i j:ℝ)/10^16
  have ha := aq_lower row row_ok i j
  have hb := bx_lower row row_ok i j
  have hb' : 0 < b := div_pos (by exact_mod_cast bx_pos row row_ok i j) (by norm_num)
  have h₀ : √(1-u.2.val*v.2.val) ≤ 1 :=
    sqrt_le_one.mpr (sub_le_self _ (mul_nonneg u.2.property.1 v.2.property.1))
  have h₁ : (1-√(1-u.2.val*v.2.val))^2 ≤ (1-a)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h₀) (sub_le_sub_left ha _) 2
  have h₂ : rootPrice (avoid u.1 v.1) ≤ (2*b)⁻¹ := by
    unfold rootPrice
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hK : kernel u v ≤ (1-a)^2 * (2*b)⁻¹ :=
    mul_le_mul h₁ h₂ (root_nonneg _) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mass_pos row row_ok i).le (mass_pos row row_ok j).le)) ?_
  have hD : 0 < pairDen row i j := by
    unfold pairDen
    have hbp : (0:ℤ) < (bx row i j:ℤ) := by exact_mod_cast bx_pos row row_ok i j
    positivity
  have hS : (pairNum row i j:ℝ) ≤ (pairPrice row i j:ℝ)*(pairDen row i j:ℝ) := by
    exact_mod_cast (le_ceil_mul (pairNum row i j) hD)
  have hDp : (0:ℝ) < pairDen row i j := by exact_mod_cast hD
  have hR := (div_le_iff₀ hDp).2 hS
  have hR' := div_le_div_of_nonneg_right hR (by norm_num : (0:ℝ) ≤ 10^18)
  convert hR' using 1
  unfold mass a b pairNum pairDen
  push_cast
  have hbz : (bx row i j:ℝ) ≠ 0 := by exact_mod_cast (bx_pos row row_ok i j).ne'
  field_simp
  ring


variable [Fintype ι]

theorem energy_bound (budget : ℤ) (ledger : (∑ i : ι, ∑ j : ι, pairPrice row i j) ≤ budget) :
    atomMoment (atom row row_ok) (mass row) (fun u=>atomMoment (atom row row_ok) (mass row) (kernel u)) ≤
      (budget:ℝ)/10^18 := by
  have he : (atomMoment (atom row row_ok) (mass row)
      (fun u=>atomMoment (atom row row_ok) (mass row) (kernel u))) =
      ∑ i : ι, ∑ j : ι,mass row i*mass row j*kernel (atom row row_ok i) (atom row row_ok j) := by
    simp only [atomMoment,mul_sum,mul_assoc]
  rw [he]
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (ι))) =>
    sum_le_sum (fun j (_ : j ∈ (univ : Finset (ι))) => probe_actual_cell row row_ok i j))
  refine le_trans h ?_
  simp_rw [← sum_div]
  have hR : (∑ i : ι, ∑ j : ι,(pairPrice row i j:ℝ)) ≤ (budget:ℝ) := by
    exact_mod_cast ledger
  exact div_le_div_of_nonneg_right hR (by norm_num)

theorem actual_cross_bound (budget : ℤ) (ledger : (∑ i : ι, ∑ j : ι, pairPrice row i j) ≤ budget)
    {P : Response.ER.Law} {ν : ChannelLaw} (hr : Regular P) (hcal : Calibrated P ν) :
    2*(∫ u, atomMoment (atom row row_ok) (mass row) (kernel u) ∂ν.toMeasure) ≤
      gramDiagonal ν+(budget:ℝ)/10^18 :=
  (kernel_true_gram hr hcal (atom row row_ok) (mass row) (atom_lt row row_ok)).trans
    (add_le_add le_rfl (energy_bound row row_ok budget ledger))

#print axioms energy_bound
#print axioms actual_cross_bound
end Response.SATSign.DotMoment.PhysicalEnergy
