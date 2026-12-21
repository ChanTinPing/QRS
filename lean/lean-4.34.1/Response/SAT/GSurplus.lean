module

public import Response.SAT.GWeight
public import Response.SATModel.UniformArm
public import Response.SAT.GSurplusData
@[expose] public section

/-! Exact conversion from the selected reference-arm measure to the
13 integer rows. No moment approximation or floating arithmetic. -/
noncomputable section
namespace Response.SAT.Disk.Geo
open MeasureTheory
namespace Surplus
open Response.SATModel.Field.Mesh
variable {x y z : Atom}


theorem grid_interval (j : ℕ) :
    (grid j : ℝ) ≤ (position j).val * N ∧
    (position j).val * N ≤ (grid j : ℝ) + 1 := by
  have e : (position j).val * N = ((N * 31^j : ℕ) : ℝ) / ((32^j : ℕ) : ℝ) := by
    unfold position
    push_cast
    rw [div_pow]
    ring
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (N*31^j) (32^j)
  · simpa only [Nat.cast_add, Nat.cast_one, grid] using up (N*31^j) (32^j) (by positivity)

theorem grid_le (j : ℕ) : grid j ≤ N := by
  have h := (grid_interval j).1.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) (position j).property.2)
  exact_mod_cast h

theorem residual (j : ℕ) :
    ((N-(grid j + 1) : ℕ) : ℝ) ≤ (N:ℝ) - (position j).val * N := by
  rcases le_total (grid j+1) N with h|h
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    exact sub_le_sub_left (grid_interval j).2 _
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (position j).property.2)

theorem estimate (hx : x ∈ small) (y : Atom) (hz : z ∈ probes) (i : ℕ) :
    price 10000 z * (price scaleWt x * (price scaleWt y *
      row i (pt 100 z) (position x.1).val (position y.1).val)) ≤ (charge i x y z:ℝ)/unit := by
  let a := grid x.1
  let b := grid y.1
  let A := (position x.1).val * N
  let B := (position y.1).val * N
  let D := 100*a*N+(N-(a+1))*z.1*b
  let R := (a+1)*(100*N-z.1*b)
  have hs : 0 < N := by decide
  have hs' : 0 < (N:ℝ) := by positivity
  have hu : 0 < unit := by decide
  have hw : 0 < scaleWt := by decide
  have ha : 0 < a := grid_ok _ hx
  have hD : 0 < D := by unfold D; positivity
  have hD' : 0 < (D:ℝ) := by positivity
  have hA : 0 < A := mul_pos (position_pos _) hs'
  have hB : 0 < B := mul_pos (position_pos _) hs'
  have uA : A ≤ N := mul_le_of_le_one_left hs'.le (position _).property.2
  have uB : B ≤ N := mul_le_of_le_one_left hs'.le (position _).property.2
  have ua : A ≤ (a:ℝ)+1 := (grid_interval _).2
  have ub : B ≤ (b:ℝ)+1 := (grid_interval _).2
  have ht : z.1*b ≤ 100*N := Nat.mul_le_mul (probes_ok.2 _ hz) (grid_le _)
  have hv : (z.1:ℝ) * B ≤ 100 * (N:ℝ) :=
    mul_le_mul (by exact_mod_cast probes_ok.2 _ hz) uB hB.le (by norm_num)
  have hd : (D:ℝ) ≤ 100*A*N+(N-A)*(z.1:ℝ)*B := by
    unfold D
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    gcongr
    · exact (grid_interval _).1
    · exact residual _
    · exact (grid_interval _).1
  have hr : A*(100*N-(z.1:ℝ)*B) ≤ (R:ℝ) := by
    unfold R
    rw [Nat.cast_mul, Nat.cast_sub ht]
    push_cast
    exact mul_le_mul ua (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (grid_interval _).1 (Nat.cast_nonneg _)) _)
      (sub_nonneg.mpr hv) (by positivity)
  have he := up (x.2*y.2*z.2*100*(a+1)*(b+1)*unit*R^i)
    (scaleWt^2*10000*D*D^i) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ he
  have hrw : row i (pt 100 z) (position x.1).val (position y.1).val =
      100*A*B/(100*A*N+(N-A)*(z.1:ℝ)*B) *
      (A*(100*N-(z.1:ℝ)*B)/(100*A*N+(N-A)*(z.1:ℝ)*B))^i := by
    simpa only [pt, A, B, Nat.cast_ofNat, mul_div_cancel_right₀ _ hs'.ne'] using
      atom_formula hs' hA uA hB.le (Nat.cast_nonneg z.1) i
  rw [hrw]
  have hu₁ : 100*A*B/(100*A*N+(N-A)*(z.1:ℝ)*B) ≤
      100*((a:ℝ)+1)*((b:ℝ)+1)/D :=
    div_le_div₀ (by positivity) (by gcongr) hD' hd
  have hu₂ := div_le_div₀ (Nat.cast_nonneg R) hr hD' hd
  have hw₁ := mul_le_mul hu₁ (pow_le_pow_left₀
    (div_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hv)) (hD'.le.trans hd)) hu₂ i)
    (by have := hD'.trans_le hd; have := sub_nonneg.mpr hv; positivity) (by positivity)
  unfold price
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw₁ (by positivity)) (by positivity)) (by positivity))
    (by positivity))
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem to_avg (L : List Slot) (f : Slot → ℝ) :
    (pack L).total f / (scaleWt : ℝ) = avg L scaleWt f := by
  induction L with
  | nil => simp [pack, SATModel.Pack.Batch.rows, SATModel.Pack.Batch.sumReal, avg]
  | cons p L ih =>
    change ((p.2 : ℝ) * f p + (pack L).total f) / (scaleWt : ℝ) =
      price scaleWt p * f p + avg L scaleWt f
    rw [add_div, ih, price, div_mul_eq_mul_div]

theorem reference (f : ER.UnitInterval → ℝ) :
    (∫ x, f x ∂surrogate.toMeasure) = avg small scaleWt (fun x => f (position x.1)) := by
  rw [surrogate, law_eval, small_mass]
  exact to_avg _ _

theorem source (i : ℕ) (hz : z ∈ probes) :
    mean i (pt 100 z) surrogate =
      avg small scaleWt fun x => avg small scaleWt fun y =>
        row i (pt 100 z) (position x.1).val (position y.1).val := by
  have h := row_int surrogate_alive.1 (pt_mem hz) i
  rw [mean, independent, integral_prod _ h, reference]
  simp only [reference]

theorem bound (i : ℕ) : image surrogate i ≤ (cost i:ℝ) / unit := by
  unfold image cost
  apply avg_upper
  intro z hz
  rw [source i hz, avg_pull]
  apply avg_upper
  intro x hx
  rw [avg_pull,avg_pull]
  apply avg_upper
  intro y _
  convert estimate hx y hz i using 1
  ring

theorem from_integer {i : ℕ} (h : verify i) :
    12.80036 * cap i * ((cost i:ℝ)/unit+0.0000071*3.9*((i:ℝ)+1)) ≤
      0.9036 * low i := by
  unfold verify at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  unfold cap low
  unfold unit at h' ⊢
  push_cast at h' ⊢
  field_simp
  linarith only [h']

end Surplus

/-- The constant is 3.9, not 4: the older provisional budget would
already overspend at index six. This lemma checks the reference side
alone, not the norm estimate motivating the budget. -/
theorem surplus : ∀ i : ℕ, i < 13 →
    12.80036 * cap i * (image Response.SATModel.Field.Mesh.surrogate i +
      0.0000071*3.9*((i:ℝ)+1)) ≤ 0.9036 * low i := by
  intro i hi
  refine le_trans ?_ (Surplus.from_integer (i := i) (Surplus.passed ⟨i,hi⟩))
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Surplus.bound i) _) (by unfold cap; positivity)

end Response.SAT.Disk.Geo
