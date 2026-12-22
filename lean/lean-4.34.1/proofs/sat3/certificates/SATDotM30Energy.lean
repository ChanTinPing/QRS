module

public import SATDotMomentLimits
public import SATDotMomentAxis
public import Response.SATSign.GridCore
@[expose] public section

/-! All 16-site Gram energy bounds for the actual mixed-band duals.
Supports and masses are literal parameters; every sum is rounded upward. -/
noncomputable section
namespace Response.SATSign.DotMoment.M30Energy
open Response.ER (UnitInterval)
open Response.SAT
open Real Finset MeasureTheory

def rows : Array (Array (ℕ×ℕ×ℕ)) :=
  #[#[(46107526935072,5898353037138,362673262286),(12923652163678,98884116007492,18387162221),(29133387170409,98610504505627,49909799352),(46863488493806,97845565309968,72768605596),(62716562818337,97317304204720,77950025015),(75191071039624,96659515016487,68377500874),(84294712311960,95000000000000,6467558502),(84202516828845,95833333333333,45589795790),(90345087617544,94300868522057,35423979480),(94300868522057,94300868522057,21256730965),(96745512878520,96745512878520,11236804594),(98206043415181,98206043415181,5506916138),(99056591418021,99056591418021,2501856465),(99543090493680,99543090493680,1036513583),(99814799636785,99814799636785,358009310),(99953500008643,99953500008643,72574706)]]

def row (r : Fin 1) (j : Fin 16) : ℕ×ℕ×ℕ := (rows[r.val]!)[j.val]!

theorem row_ok (r : Fin 1) (j : Fin 16) :
    (row r j).1<10^14 ∧ (row r j).2.1≤10^14 ∧ 0<(row r j).2.2 := by
  revert r j
  decide +kernel

def atom (r : Fin 1) (j : Fin 16) : Input :=
  (⟨((row r j).1:ℝ)/10^14,
    ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast (row_ok r j).1.le)⟩⟩,
   ⟨((row r j).2.1:ℝ)/10^14,
    ⟨by positivity,(div_le_one (by norm_num)).mpr (by exact_mod_cast (row_ok r j).2.1)⟩⟩)
def mass (r : Fin 1) (j : Fin 16) : ℝ := ((row r j).2.2:ℝ)/10^12
theorem atom_lt (r : Fin 1) (j : Fin 16) : (atom r j).1.val<1 :=
  (div_lt_one (by norm_num)).mpr (by exact_mod_cast (row_ok r j).1)
theorem mass_pos (r : Fin 1) (j : Fin 16) : 0<mass r j :=
  div_pos (by exact_mod_cast (row_ok r j).2.2) (by norm_num)
variable (r : Fin 1)

def sqUnits (n : Nat) : Nat :=
  Nat.sqrt ((100000000000000^2-n)*10000)

theorem sqUnits_lower {n : Nat} (hn : n ≤ 100000000000000^2) :
    (sqUnits n:ℝ)/10^16 ≤ √(1-(n:ℝ)/10^28) := by
  have h := Real.nat_sqrt_le_real_sqrt (a := (100000000000000^2-n)*10000)
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_pow] at h
  simp only [Nat.cast_ofNat] at h
  have hh : (100000000000000^2-(n:ℝ))*10000 =
      (10000000000000000:ℝ)^2*(1-(n:ℝ)/10^28) := by norm_num; ring
  rw [hh, sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : (0:ℝ)≤10000000000000000)] at h
  unfold sqUnits
  norm_num at h ⊢
  linarith only [h]

def aq (i j : Fin 16) := sqUnits ((row r i).2.1 * (row r j).2.1)
def bx (i j : Fin 16) := sqUnits ((row r i).1 * (row r j).1)

theorem aq_lower (i j : Fin 16) :
    (aq r i j:ℝ)/10^16 ≤ √(1-(atom r i).2.val*(atom r j).2.val) := by
  have h := sqUnits_lower (mul_le_mul' (row_ok r i).2.1 (row_ok r j).2.1)
  unfold aq atom
  rw [Nat.cast_mul] at h
  convert h using 2
  push_cast
  norm_num
  ring

theorem bx_lower (i j : Fin 16) :
    (bx r i j:ℝ)/10^16 ≤ √(1-(atom r i).1.val*(atom r j).1.val) := by
  have h := sqUnits_lower (mul_le_mul' (row_ok r i).1.le (row_ok r j).1.le)
  unfold bx atom
  rw [Nat.cast_mul] at h
  convert h using 2
  push_cast
  norm_num
  ring

set_option maxRecDepth 16000 in
theorem bx_pos : ∀ i j, 0 < bx r i j := by
  revert r
  decide +kernel

def pairNum (i j : Fin 16) : ℤ :=
  (row r i).2.2*(row r j).2.2*(10000000000000000-(aq r i j:ℤ))^2*10^18

def pairDen (i j : Fin 16) : ℤ := 2*10^24*10^16*(bx r i j:ℤ)

def pairPrice (i j : Fin 16) : ℤ := ceilDiv (pairNum r i j) (pairDen r i j)

theorem probe_actual_cell (i j : Fin 16) :
    mass r i*mass r j*kernel (atom r i) (atom r j) ≤
      (pairPrice r i j:ℝ)/10^18 := by
  let u := atom r i
  let v := atom r j
  let a := (aq r i j:ℝ)/10^16
  let b := (bx r i j:ℝ)/10^16
  have ha := aq_lower r i j
  have hb := bx_lower r i j
  have hb' : 0 < b := div_pos (by exact_mod_cast bx_pos r i j) (by norm_num)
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
      (mul_nonneg (mass_pos r i).le (mass_pos r j).le)) ?_
  have hD : 0 < pairDen r i j := by
    unfold pairDen
    have hbp : (0:ℤ) < (bx r i j:ℤ) := by exact_mod_cast bx_pos r i j
    positivity
  have hS : (pairNum r i j:ℝ) ≤ (pairPrice r i j:ℝ)*(pairDen r i j:ℝ) := by
    exact_mod_cast (le_ceil_mul (pairNum r i j) hD)
  have hDp : (0:ℝ) < pairDen r i j := by exact_mod_cast hD
  have hR := (div_le_iff₀ hDp).2 hS
  have hR' := div_le_div_of_nonneg_right hR (by norm_num : (0:ℝ) ≤ 10^18)
  convert hR' using 1
  unfold mass a b pairNum pairDen
  push_cast
  have hbz : (bx r i j:ℝ) ≠ 0 := by exact_mod_cast (bx_pos r i j).ne'
  field_simp
  ring


def budget (r : Fin 1) : ℤ := (![69477494634729347] : Fin 1 → ℤ) r

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem ledger : ∀ r : Fin 1, (∑ i : Fin 16, ∑ j : Fin 16,pairPrice r i j) ≤ budget r := by
  decide +kernel

theorem energy_bound :
    atomMoment (atom r) (mass r) (fun u=>atomMoment (atom r) (mass r) (kernel u)) ≤
      (budget r:ℝ)/10^18 := by
  have he : (atomMoment (atom r) (mass r)
      (fun u=>atomMoment (atom r) (mass r) (kernel u))) =
      ∑ i : Fin 16, ∑ j : Fin 16,mass r i*mass r j*kernel (atom r i) (atom r j) := by
    simp only [atomMoment,mul_sum,mul_assoc]
  rw [he]
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 16))) =>
    sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin 16))) => probe_actual_cell r i j))
  refine le_trans h ?_
  simp_rw [← sum_div]
  have hR : (∑ i : Fin 16, ∑ j : Fin 16,(pairPrice r i j:ℝ)) ≤ (budget r:ℝ) := by
    exact_mod_cast (ledger r)
  exact div_le_div_of_nonneg_right hR (by norm_num)

theorem actual_cross_bound {ρ : Response.ER.Law} {ν : ChannelLaw}
    (hr : Regular ρ) (hcal : Calibrated ρ ν) :
    2*(∫ u, atomMoment (atom r) (mass r) (kernel u) ∂ν.toMeasure) ≤
      gramDiagonal ν+(budget r:ℝ)/10^18 :=
  (kernel_true_gram hr hcal (atom r) (mass r) (atom_lt r)).trans
    (add_le_add le_rfl (energy_bound r))

#print axioms energy_bound
#print axioms actual_cross_bound
end Response.SATSign.DotMoment.M30Energy
