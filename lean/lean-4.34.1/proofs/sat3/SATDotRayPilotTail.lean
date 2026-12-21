module

public import Response.SATModel.Certified
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def chargeHi (v r j : ℕ) :=
  (10^16 * (10^19 * v + r) * 32^j) / (r*10^19*31^j) + 1

theorem charge_bound (v r j : ℕ) (hr : 0 < r) :
    (((v:ℝ)/r + 1/10^19)/(position j).val)*10^16 ≤ (chargeHi v r j:ℝ) := by
  have h := Nat.lt_mul_div_succ (10^16*(10^19*v+r)*32^j)
    (show 0 < r*10^19*31^j by positivity)
  have h' : (10:ℝ)^16*(10^19*v+r)*32^j ≤
      (r*10^19*31^j:ℝ) * (chargeHi v r j:ℝ) := by
    unfold chargeHi
    exact_mod_cast h.le
  rw [position]
  simp only [div_pow]
  field_simp
  linarith only [h']

def tabHi (p : Slot) := chargeHi (splitPower (hitNat Q p.1) 1594) (Q^part 1594) p.1

def fall (x : UnitInterval) := (1-x.val)^1594/x.val

theorem local_hi (p : Slot) : fall (position p.1)*10^16 ≤ (tabHi p:ℝ) := by
  have hq : 0 < Q := by decide
  have hb := ((survival_round p.1).window32 hq 1594).cost
  have hr : (((1594%32:ℕ):ℝ)+33*((1594/32:ℕ):ℝ))/Q ≤ 1/10^19 := by
    norm_num [Q]
  apply le_trans _ (charge_bound (splitPower (hitNat Q p.1) 1594) (Q^part 1594) p.1 (pow_pos hq _))
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (position_pos _).le
  rw [Nat.cast_pow]
  exact sub_le_iff_le_add'.mp (hb.trans hr)

theorem pilot_sum : (∫ x, fall x ∂trial.toMeasure) ≤ 0.0000024 := by
  have hi : ((pack pilot).read tabHi:ℝ) ≤ 24*10^27 := by
    exact_mod_cast (show (pack pilot).read tabHi ≤ 24*10^27 by decide +kernel)
  have hh := (pack pilot).mono local_hi
  rw [(pack pilot).scale,←(pack pilot).agree tabHi] at hh
  rw [trial,law_eval,pilot_mass]
  push_cast
  linarith only [hi,hh]

theorem pilot_at : hit trial 1594 ≤ 0.00000000293 := by
  have hp : (ticks 1594:ℝ) ≤ 292*10^9 := by
    exact_mod_cast (show ticks 1594 ≤ 292*10^9 by decide +kernel)
  have ht := (tick_below 1594 (by decide)).cost
  linarith only [hp,ht]

theorem pilot_hit_tail (n : ℕ) :
    ∑ i ∈ range n, hit trial (1594+i)^2 ≤ (0.0000000000000071:ℝ) := by
  have hp : (∑ i ∈ range n, hit trial (1594+i)) ≤ 0.0000024 := by
    apply le_trans _ pilot_sum
    unfold hit
    rw [←integral_finsetSum _ (by intro i _;exact SAT.compact_int (by fun_prop))]
    have hi : Integrable fall trial.toMeasure := (deposit_int _ _).smul_measure ENNReal.ofReal_ne_top
    apply integral_mono_ae (SAT.compact_int (by fun_prop)) hi
    filter_upwards [trial_alive.1] with x hx
    have he := geom_sum_mul_neg (1-x.val) n
    rw [sub_sub_cancel] at he
    simp only [pow_add,←mul_sum,fall,le_div_iff₀ hx,mul_assoc,he]
    have h := sub_nonneg.mpr x.property.2
    exact mul_le_of_le_one_right (pow_nonneg h _) (sub_le_self _ (pow_nonneg h _))
  have hm (i : ℕ) : hit trial (1594+i) ≤ 0.00000000293 := by
    apply le_trans _ pilot_at
    unfold hit
    apply integral_mono (SAT.compact_int (by fun_prop)) (SAT.compact_int (by fun_prop))
    intro x
    exact pow_le_pow_of_le_one (sub_nonneg.mpr x.property.2) (sub_le_self _ x.property.1)
      (Nat.le_add_right _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 0.00000000293)).trans
    (by norm_num))
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hm i) (hit_mem _ _).1)

#print axioms pilot_hit_tail
end Response.SATModel.Field.Mesh.Ray
