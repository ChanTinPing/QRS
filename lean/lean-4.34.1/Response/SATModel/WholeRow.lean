module

public import Response.SATModel.Blocks
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

variable {t k : ℕ}

/-- Decode a whole row at a given dyadic scale. -/
theorem row_cost (ht : t ≤ 10) (hk : k < 128) :
    (k:ℝ)*((2*(2:ℝ)^t-1)/Q)+2*(k:ℝ)/Q ≤ 0.000000000000000001 := by
  have h₁ : (2:ℝ)^t ≤ 2^10 := pow_le_pow_right₀ (by norm_num) ht
  have h₂ : (k:ℝ) < 128 := by exact_mod_cast hk
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)
  unfold Q;linarith only [h₂,h₃]

theorem actual_read (ht : t ≤ 10) (hk : k < 128) :
    Below (moment (updateLaw surrogate) (2^t*k)) ((baseNum t k:ℝ)/bmass k)
      0.000000000000000001 := by
  have hq : 0 < Q := by decide
  have hm : 0 < (pair small).mass := by rw [pair_small];decide
  have hb : (pair small).mass*Q^7 < large := by rw [pair_small];decide +kernel
  have hu (ij : Slot × Slot) := Below.step hq (idle.avoid (by decide) hq ij) t
  have h := (pair small).block hq hm hb hu (show k < 2^7 from hk)
  dsimp only at h
  change (baseNum t k:ℝ)/(((pair small).mass*Q^digits 7 k:ℕ):ℝ) ≤ _ ∧
    _ ≤ (baseNum t k:ℝ)/(((pair small).mass*Q^digits 7 k:ℕ):ℝ) + _ + _ at h
  simp only [pair_small,←pow_mul (reading _ _)] at h
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_,(moment_mem _ _).2,?_⟩ <;>
    rw [←read_update,surrogate,idle.price small small_pos,pair_small,bmass]
  · exact h.1
  · linarith only [h.2,row_cost ht hk]

theorem survival_round (i : ℕ) :
    Below (1 - (position i).val) ((hitNat Q i:ℝ)/Q) (1/(Q:ℝ)) := by
  apply Below.floor (by decide) (pow_pos (by decide) _)
    (sub_le_self _ (position_pos i).le)
  have h : 31^i ≤ 32^i := Nat.pow_le_pow_left (by decide) i
  simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_pow]
  simp only [position,div_pow,Nat.cast_ofNat]
  field_simp

/-- Moments indexed by the power, including zero, rather than
by its offset in a square-summable vector. -/
def hit (C : Law) (j : ℕ) := ∫ x,(1-x.val)^j ∂C.toMeasure

theorem hit_coord {C : Law} (hc : Alive C) (n : ℕ) :
    hit C (n+1) = coord (spectrum C) n :=
  (spectrum_coord hc n).symm

theorem hit_mem (C : Law) (j : ℕ) : hit C j ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg fun z => pow_nonneg (sub_nonneg.mpr z.property.2) _
  · have h := integral_mono (μ := C.toMeasure) (f := fun z => (1-z.val)^j)
      (SAT.compact_int (by fun_prop)) (integrable_const (1:ℝ))
      (fun z => pow_le_one₀ (sub_nonneg.mpr z.property.2) (sub_le_self _ z.property.1))
    simpa only [hit,integral_const,probReal_univ,one_smul] using h

theorem trial_read (ht : t ≤ 10) (hk : k < 128) :
    Below (hit trial (2^t*k)) ((cellNum t k:ℝ)/bmass k)
      0.000000000000000001 := by
  have hq : 0 < Q := by decide
  have hm : 0 < (pack pilot).mass := pilot_pos
  have hb : (pack pilot).mass*Q^7 < large := by
    change purse pilot*Q^7 < large
    rw [pilot_mass];decide +kernel
  have hu (i : Slot) := Below.step hq (survival_round i.1) t
  have h := (pack pilot).block hq hm hb hu (show k < 2^7 from hk)
  dsimp only at h
  change (digit large (pilotCode t) k:ℝ)/((purse pilot*Q^digits 7 k:ℕ):ℝ) ≤
    (pack pilot).total _ / purse pilot ∧
    (pack pilot).total _ / purse pilot ≤
    (digit large (pilotCode t) k:ℝ)/((purse pilot*Q^digits 7 k:ℕ):ℝ) + _ + _ at h
  simp only [pilot_mass,←pow_mul ((1:ℝ)-_)] at h
  have hh : (cellNum t k:ℝ)/bmass k =
      (digit large (pilotCode t) k:ℝ) / ((10^18*Q^digits 7 k:ℕ):ℝ) := by
    rw [cellNum,bmass,Nat.cast_mul]
    have he : (10^18:ℕ)*(10^18*Q^digits 7 k)=sampleMass*Q^digits 7 k := by
      rw [←mul_assoc];rfl
    rw [←he,Nat.cast_mul]
    rw [mul_comm _ ((10^18:ℕ):ℝ),mul_div_mul_left _ _ (by positivity)]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_,(hit_mem _ _).2,?_⟩ <;>
    rw [hh,hit,trial,law_eval,pilot_mass]
  · exact h.1
  · linarith only [h.2,row_cost ht hk]

#print axioms actual_read
#print axioms trial_read
end Response.SATModel.Field.Mesh
