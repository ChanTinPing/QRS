module

public import Response.SATModel.Drip
public import Response.SATModel.UnitLog
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem position_held (i : ℕ) :
    Below ((unitFactor i:ℝ)/cash) (1-(position i).val) (1/(cash:ℝ)) := by
  have hf := Below.floor cash_pos (v := cash * 31^i) (w:=32^i)
    (by positivity) (position i).property.2 (by
      unfold position
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
      ring)
  have hm : cash * 31^i / 32^i ≤ cash := by
    have ht := hf.under.trans (position i).property.2
    rw [div_le_iff₀ cash_real,one_mul] at ht
    exact_mod_cast ht
  rw [unitFactor,Nat.cast_sub hm,sub_div,div_self cash_real.ne']
  exact ⟨sub_nonneg.mpr (position i).property.2,sub_le_sub_left hf.under _,
    sub_le_self _ hf.low,by linarith only [hf.cost]⟩

theorem key_below (i k : ℕ) :
    Below (((unitFactor i:ℝ)/cash)^(k+1)) ((key (k+1) i:ℝ)/cash) (1/(cash:ℝ)) := by
  rw [key,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  apply Below.floor cash_pos (Nat.pow_pos cash_pos) ((position_held i).pow (k+1)).up
  have h := cash_real
  rw [Nat.cast_pow,Nat.cast_pow,div_pow,pow_succ (cash:ℝ)]
  field_simp

theorem key_close {k : ℕ} (hk : k ≤ 72) (i : ℕ) :
    |(key k i:ℝ)/cash - block k i i| ≤ 1/10^50 := by
  cases k with
  | zero =>
    rw [key,ite_eq_left rfl,Nat.cast_mul,block,ite_eq_left rfl,
      mul_div_cancel_right₀ _ cash_real.ne',sub_self,abs_zero]
    norm_num
  | succ k =>
    have hf := (position_held i).pow (k+1)
    have hs := key_below i k
    have hu : ((k+1:ℕ):ℝ) ≤ 72 := by exact_mod_cast hk
    rw [block,ite_eq_right (Nat.succ_ne_zero _),Nat.sub_self,show (position 0).val = 1 from
      pow_zero _,mul_one,abs_le]
    have hq : (cash:ℝ) = 10^54 := by rw [cash,Nat.cast_pow,Nat.cast_ofNat]
    rw [hq] at hs hf ⊢
    constructor <;> linarith only [hf.cost,hf.under,hs.cost,hs.under,hu]

theorem int_round (a b : ℤ) (hb : 0 < b) :
    |((a/b:ℤ):ℝ) - (a:ℝ)/b| ≤ 1 := by
  have h : (((a/b:ℤ):ℝ)*b) ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h' : (a:ℝ) - (((a/b:ℤ):ℝ)*b) ≤ b := by
    exact_mod_cast (show a - a/b*b ≤ b by rw [mul_comm,←Int.emod_def]; exact (Int.emod_lt_of_pos a hb).le)
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  rw [abs_le]
  constructor
  · have he : (a:ℝ)/b ≤ ((a/b:ℤ):ℝ) + 1 := (div_le_iff₀ hp).mpr (by linarith only [h'])
    linarith only [he]
  · linarith only [(le_div_iff₀ hp).mpr h]

theorem painted (u : ℤ) (k : ℕ) :
    |((paint k u:ℤ):ℝ)/(cash:ℝ)^2 - ((u:ℝ)/(cash:ℝ)^2)*(position k).val| ≤ 1/10^50 := by
  have he := int_round (u*31^k) (32^k) (by positivity)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  rw [paint,show (position k).val = (31/32:ℝ)^k from rfl,div_pow,
    show (u:ℝ)/cash^2*(31^k/32^k) = ((u:ℝ)*31^k/32^k)/cash^2 by ring,
    ←sub_div,abs_div,abs_of_nonneg (sq_nonneg (cash:ℝ))]
  exact (div_le_div_of_nonneg_right he (sq_nonneg _)).trans (by norm_num [cash])

#print axioms key_close
#print axioms painted
end Response.SATModel.Field.Mesh
