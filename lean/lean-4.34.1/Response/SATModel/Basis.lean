module

public import Response.SATModel.Compression
@[expose] public section

/-!
# The actual finite compression in ordinary power coordinates

In row i the physical variable is h_i. The Hilbert inner product has
weight 1/(i+1); it is not the unweighted inner product of power rows.
-/
noncomputable section
namespace Response.SATModel.Field
open Real Finset
open scoped RealInnerProductSpace

def tick (i : ℕ) : Space :=
  lp.single 2 i (1 / √((i:ℝ)+1))

theorem tick_coord (i j : ℕ) : coord (tick i) j = if j=i then 1 else 0 := by
  by_cases h : j=i
  · subst j
    rw [coord,tick,lp.single_apply_self,div_mul_cancel₀ _ (by positivity),ite_eq_left rfl]
  rw [coord,tick,lp.single_apply_ne _ _ _ h,zero_mul,ite_eq_right h]

theorem tick_inner (i : ℕ) (x : Space) : ⟪tick i,x⟫ = coord x i / ((i:ℝ)+1) := by
  apply (coord_inner _ _).unique
  simpa [tick_coord] using
    (hasSum_single i (f := fun n => coord (tick i) n * coord x n / ((n:ℝ)+1))
      (fun b hb => by simp [tick_coord,hb]))

theorem ticks (x : Space) : HasSum (fun i => coord x i • tick i) x := by
  refine (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) x).congr_fun ?_
  intro i
  apply lp.ext
  funext j
  by_cases h : j=i
  · subst j
    simp only [lp.single_apply_self,FunLike.coe_smul,Pi.smul_apply,tick,coord,smul_eq_mul]
    field_simp
  simp only [FunLike.coe_smul,Pi.smul_apply,tick,lp.single_apply_ne _ _ _ h,smul_zero]

def Narrow (N : ℕ) (x : Space) := ∀ i : ℕ, N ≤ i → coord x i = 0

def cut (N : ℕ) (x : Space) := ∑ i ∈ range N,coord x i • tick i

theorem coord_total {ι : Type} (s : Finset ι) (x : ι → Space) (i : ℕ) :
    coord (∑ j ∈ s,x j) i = ∑ j ∈ s,coord (x j) i := by
  simp only [coord,FunLike.coe_sum,Finset.sum_apply,Finset.sum_mul]

theorem cut_coord (N : ℕ) (x : Space) (i : ℕ) :
    coord (cut N x) i = if i < N then coord x i else 0 := by
  simp [cut,coord_total,coord_smul,tick_coord]

theorem cut_narrow (N : ℕ) (x : Space) : Narrow N (cut N x) := by
  intro i hi
  rw [cut_coord,ite_eq_right (not_lt.mpr hi)]

theorem Narrow.fixed {N : ℕ} {x : Space} (hx : Narrow N x) : cut N x = x := by
  apply coord_ext
  intro i
  rw [cut_coord]
  split
  · rfl
  · exact (hx i (by omega)).symm

theorem Narrow.inner {N : ℕ} {x : Space} (hx : Narrow N x) (z : Space) :
    ⟪x,z⟫ = ∑ i ∈ range N,coord x i * (coord z i / ((i:ℝ)+1)) := by
  conv_lhs => rw [←hx.fixed]
  simp only [cut,sum_inner,real_inner_smul_left,tick_inner]

theorem cut_norm (N : ℕ) (x : Space) : ‖cut N x‖ ≤ ‖x‖ := by
  have h : ⟪cut N x,cut N x⟫ = ⟪cut N x,x⟫ := by
    rw [(cut_narrow _ _).inner,(cut_narrow _ _).inner]
    exact sum_congr rfl (fun i hi => by rw [cut_coord,ite_eq_left (mem_range.mp hi)])
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (cut N x) x)
  rw [← h,real_inner_self_eq_norm_mul_norm] at hh
  rcases (norm_nonneg (cut N x)).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (norm_nonneg _)
  exact le_of_mul_le_mul_left hh hz

def rows (K : Form) (x y : Space) (N M : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range M, coord x i * coord y j * K (tick i) (tick j)

theorem Narrow.rows_eq {N M : ℕ} {x y : Space} (hx : Narrow N x) (hy : Narrow M y) (K : Form) :
    K x y = rows K x y N M := by
  conv_lhs => rw [←hx.fixed,←hy.fixed]
  simp only [cut,rows,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

theorem narrow_excess (z : Space) : Narrow 62 (excess.mul z) := by
  intro i hi
  rw [Weight.coord_mul,excess_off hi,zero_mul]

theorem price_excess (z : Space) :
    excess.size z ^ 2 = ∑ i ∈ range 62,
      coord (excess.mul z) i ^ 2 / (((i:ℝ)+1) * excess i) := by
  rw [Weight.size_sq,real_inner_comm,(narrow_excess z).inner]
  apply sum_congr rfl
  intro i hi
  have h := (excess_on (mem_range.mp hi)).1
  rw [Weight.coord_mul]
  field_simp

#print axioms price_excess
#print axioms Narrow.rows_eq
end Response.SATModel.Field
