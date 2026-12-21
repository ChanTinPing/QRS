module

public import ZigzagCellActivityBounds
@[expose] public section

/-! Explicit activity bounds for three vertices, one below the cap,
and the cap itself. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem scaledPlacementTerm_le_expected {x b i : ℕ} (hb : 0 < b) (hxb : b < x)
    (hi : 0 < i) (hib : i ≤ b) (room : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ)) :
    ((x:ℝ)/b)*placementTerm x b b i ≤
      2*((x:ℝ)/b)^2*(b.choose i:ℝ)^2/expected x i := by
  let D : ℝ := ((x-b:ℕ):ℝ)
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have d : 0 < D := by unfold D; exact_mod_cast Nat.sub_pos_of_lt hxb
  have expP : 0 < expected x i := by
    unfold expected
    exact div_pos (by exact_mod_cast Nat.choose_pos (hib.trans hxb.le)) (by positivity)
  have desc : ((b-1).descFactorial (i-1):ℝ)*b = (i.factorial:ℝ)*(b.choose i:ℝ) := by
    obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    obtain ⟨I,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    norm_num only [Nat.succ_sub_one]
    exact_mod_cast (mul_comm (B.descFactorial I) (B+1)).trans
      ((Nat.succ_descFactorial_succ B I).symm.trans (Nat.descFactorial_eq_factorial_mul_choose _ _))
  have desc' : ((b-1).descFactorial (i-1):ℝ) = (i.factorial:ℝ)*(b.choose i:ℝ)/b :=
    (eq_div_iff bp.ne').mpr desc
  have factor : (x:ℝ)/D = 1+(b:ℝ)/D := by
    unfold D
    rw [Nat.cast_sub hxb.le]
    field_simp [show (x:ℝ)-b ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast hxb.ne')]
    ring
  have power : ((x:ℝ)/D)^i ≤ 2 := by
    rw [factor]
    refine (pow_le_pow_left₀ (b:=exp ((b:ℝ)/D)) (by positivity) ?_ i).trans ?_
    · linarith [add_one_le_exp ((b:ℝ)/D)]
    rw [← exp_natCast_mul,← mul_div_assoc]
    have h : ((i:ℝ)*(b:ℝ))/D ≤ 1/2 := by
      apply (div_le_iff₀ d).mpr
      have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hib : (i:ℝ) ≤ b) bp.le
      change 2*(b:ℝ)^2 ≤ D at room
      nlinarith
    apply (exp_le_exp.mpr h).trans
    rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (exp_pos _),← exp_neg]
    linarith [add_one_le_exp (-(1:ℝ)/2)]
  have ratio : (x.descFactorial i:ℝ)/D^i ≤ 2 := by
    rw [div_pow] at power
    exact (div_le_div_of_nonneg_right (by exact_mod_cast x.descFactorial_le_pow i) (by positivity)).trans power
  have eq : ((x:ℝ)/b)*placementTerm x b b i*expected x i =
      ((x:ℝ)/b)^2*(b.choose i:ℝ)^2*((x.descFactorial i:ℝ)/D^i) := by
    unfold placementTerm expected D
    rw [desc',Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,one_div_pow]
    field_simp [d.ne',bp.ne',show (0:ℝ) < (2:ℝ)^(i.choose 2) by positivity]
  apply (le_div_iff₀ expP).mpr
  rw [eq]
  exact (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by ring)

theorem scaledPlacementTerm_below_le {x b : ℕ} (hb : 2 ≤ b) (hxb : b < x)
    (room : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ)) :
    ((x:ℝ)/b)*placementTerm x b b (b-1) ≤ 2*(x:ℝ)^2/expected x (b-1) := by
  have h := scaledPlacementTerm_le_expected (by omega : 0 < b) hxb
    (by omega : 0 < b-1) (Nat.sub_le b 1) room
  have eq : (b.choose (b-1):ℝ) = b := by
    obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simpa only [Nat.succ_sub_one,Nat.cast_succ] using
      (show ((B+1).choose B:ℝ) = (B+1:ℕ) by exact_mod_cast Nat.choose_succ_self_right B)
  rw [eq] at h
  exact h.trans_eq (by
    have bpos : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    field_simp [bpos.ne'])

theorem scaledPlacementTerm_cap_le {x b : ℕ} (hb : 0 < b) (hxb : b < x)
    (room : 2*(b:ℝ)^2 ≤ ((x-b:ℕ):ℝ)) :
    ((x:ℝ)/b)*placementTerm x b b b ≤ 2*((x:ℝ)/b)^2/expected x b := by
  simpa only [Nat.choose_self,Nat.cast_one,one_pow,mul_one] using
    scaledPlacementTerm_le_expected hb hxb hb le_rfl room

theorem scaledPlacementTerm_three_le {x b : ℕ} (hb : 0 < b) (hx : 0 < x)
    (room : (x:ℝ)/2 ≤ ((x-b:ℕ):ℝ)) :
    ((x:ℝ)/b)*placementTerm x b b 3 ≤ 64*(b:ℝ)^4/x := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have d : 0 < ((x-b:ℕ):ℝ) := by linarith
  have a : (b.choose 3:ℝ) ≤ (b:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow b 3
  have c : ((b-1).descFactorial (3-1):ℝ) ≤ (b:ℝ)^2 := by
    exact_mod_cast ((b-1).descFactorial_le_pow 2).trans (Nat.pow_le_pow_left (Nat.sub_le b 1) 2)
  have inv : 1/((x-b:ℕ):ℝ) ≤ 2/(x:ℝ) := by
    apply (div_le_div_iff₀ d xp).mpr
    linarith
  unfold placementTerm
  norm_num only [show (3:ℕ).choose 2 = 3 from rfl,show (2:ℝ)^3 = 8 by norm_num]
  calc
    _ ≤ ((x:ℝ)/b)*((b:ℝ)^3*x*(b:ℝ)^2*8*(2/(x:ℝ))^3) := by gcongr
    _ = _ := by field_simp [bp.ne',xp.ne']; ring

end Response.Zigzag.Replica.FibreRepair
