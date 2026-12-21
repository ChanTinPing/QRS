module

public import Response.SATModel.Tariff
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem truncation (x : ℝ) (hx : |x| ≤ 1/3) :
    |(∑ j ∈ range 72,x^(j+1)/((j:ℝ)+1))+ log (1-x)| ≤ 1/(2*3^72) := by
  apply (Real.abs_log_sub_add_sum_range_le (hx.trans_lt (by norm_num)) 72).trans
  apply (div_le_div₀ (by norm_num)
    (pow_le_pow_left₀ (abs_nonneg _) hx 73) (by norm_num : (0:ℝ)<1-1/3)
    (sub_le_sub_left hx 1)).trans
  norm_num

theorem price_poly {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |poly v - log (1+v)| ≤ 1/3^72 := by
  have ht := truncation (1/3) (by norm_num)
  have hu := truncation ((1-2*v)/3) (by rw [abs_le];constructor <;> linarith only [hv.1,hv.2])
  have hi : 1-(1-2*v)/3 = (1+v)*(1-1/3) := by ring
  rw [hi,Real.log_mul (by linarith only [hv.1]) (by norm_num)] at hu
  rw [poly_eq,abs_le]
  exact ⟨by linarith only [(abs_le.mp ht).1,(abs_le.mp hu).2],
    by linarith only [(abs_le.mp ht).2,(abs_le.mp hu).1]⟩

def block (k i j : ℕ) : ℝ :=
  if k=0 then i else ((1-(position i).val)*(position (j-i)).val)^k

def approxCharge (i j : ℕ) : ℝ :=
  (i:ℝ) * poly (1/31) - poly ((1-(position i).val)*(position (j-i)).val)

def sitePair (i j : ℕ) := ⟪letter (position i),letter (position j)⟫

theorem slit (i j : ℕ) (hij : i ≤ j) :
    sitePair i j = (i:ℝ)*log (1+1/31) - log (1+(1-(position i).val)*(position (j-i)).val) := by
  rw [sitePair,letter_pos (position_pos _),letter_pos (position_pos _),atom_inner,hitCost]
  have he : 1-(1-(position i).val)*(1-(position j).val) =
      (position i).val*(1+(1-(position i).val)*(position (j-i)).val) := by
    have ht : (position j).val = (position i).val * (position (j-i)).val := by
      unfold position;simp only
      rw [←pow_add,Nat.add_sub_of_le hij]
    rw [ht];ring
  have hv := mul_nonneg (sub_nonneg.mpr (position i).property.2) (position (j-i)).property.1
  rw [he,Real.log_mul (position_pos _).ne' (by linarith only [hv])]
  have hi : log (position i).val = -(i:ℝ)*log (1+1/31) := by
    change log ((31/32:ℝ)^i) = _
    rw [log_pow,show (1+1/31:ℝ)=(31/32)⁻¹ by norm_num,log_inv];ring
  rw [hi];ring

theorem quoted_fee {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 860) :
    |approxCharge i j - sitePair i j| ≤ 0.0000000000000000000000000000001 := by
  have hq := price_poly (v:=1/31) (by constructor <;> norm_num)
  have hr := price_poly (v:=(1-(position i).val)*(position (j-i)).val)
    (Upper.unit_mul ⟨sub_nonneg.mpr (position i).property.2,
      sub_le_self _ (position i).property.1⟩ (position (j-i)).property)
  have hi : (i:ℝ) ≤ 860 := by exact_mod_cast hij.trans hj
  rw [approxCharge,slit _ _ hij]
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hq).1 (Nat.cast_nonneg (α:=ℝ) i)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hq).2 (Nat.cast_nonneg (α:=ℝ) i)
  rw [abs_le]
  constructor <;> linarith only [hi,h1,h2,(abs_le.mp hr).1,(abs_le.mp hr).2]

#print axioms quoted_fee
end Response.SATModel.Field.Mesh
