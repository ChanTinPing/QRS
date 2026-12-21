module

public import Response.ER.Forced
@[expose] public section
open Matrix Finset Real Set
noncomputable section
namespace Response.ER
variable {V I Ω : Type} {k : ℕ}

def feature (s : Solutions V k) (u : I → UnitInterval) (c : Fin k) : V ⊕ I → ℝ :=
  Sum.elim (fun i => forced s i c) (fun a => survives s * ((1-(u a).val)/k))

theorem feature_nonneg (s : Solutions V k) (u : I → UnitInterval) (c : Fin k) (i : V ⊕ I) :
    0 ≤ feature s u c i := by
  cases i with
  | inl v => exact (forced_mem s v c).1
  | inr a =>
    exact mul_nonneg (survives_mem s).1 (div_nonneg (sub_nonneg.mpr (u a).property.2) (Nat.cast_nonneg _))

theorem feature_sum (hk : 2 ≤ k) (s : Solutions V k) (u : I → UnitInterval) (i : V ⊕ I) :
    ∑ c, feature s u c i ≤ survives s := by
  cases i with
  | inl v => exact forced_sum s v
  | inr a =>
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    simp only [feature,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_left_comm,mul_div_cancel₀ _ hp.ne']
    exact mul_le_of_le_one_right (survives_mem s).1 (sub_le_self _ (u a).property.1)

def shared (s : Solutions V k) (u : I → UnitInterval) (i j : V ⊕ I) :=
  ∑ c, feature s u c i * feature s u c j

theorem shared_bounds (hk : 2 ≤ k) (s : Solutions V k) (u : I → UnitInterval) (i j : V ⊕ I) :
    shared s u i j ∈ Icc (0:ℝ) (survives s) := by
  refine ⟨sum_nonneg fun c _ => mul_nonneg (feature_nonneg s u c i) (feature_nonneg s u c j),?_⟩
  apply le_trans _ (feature_sum hk s u i)
  apply sum_le_sum
  intro c hc
  apply mul_le_of_le_one_right (feature_nonneg s u c i)
  exact (single_le_sum (f := fun b => feature s u b j)
    (fun b _ => feature_nonneg s u b j) hc).trans ((feature_sum hk s u j).trans (survives_mem s).2)

theorem shared_field (hk : 2 ≤ k) (s : Solutions V k) (u : I → UnitInterval) (a b : I) :
    survives s - shared s u (.inr a) (.inr b) = survives s * q k (u a) (u b) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simp only [shared,feature,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q]
  unfold survives
  split
  · field_simp
  · ring

def mark (s : Solutions V k) (i : V) (x : UnitInterval) :=
  x.val * survives s + (1-x.val)/k * ∑ c, survives (forbid s i c)

theorem shared_mark (hk : 2 ≤ k) (s : Solutions V k) (u : I → UnitInterval) (i : V) (a : I) :
    survives s - shared s u (.inl i) (.inr a) = mark s i (u a) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h (c : Fin k) : forced s i c * survives s = forced s i c := by
    unfold forced survives
    split_ifs <;> grind
  simp only [shared,feature,Sum.elim_inr,Sum.elim_inl,mark,forbid_survives,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,h,← sum_mul]
  field_simp
  ring

def average [Fintype Ω] (w : Ω → ℝ) (s : Ω → Solutions V k) (f : Solutions V k → ℝ) :=
  ∑ o, w o * f (s o)

def kernel [Fintype Ω] (w : Ω → ℝ) (s : Ω → Solutions V k) (u : I → UnitInterval) :=
  Matrix.of (fun i j => average w s (fun t => shared t u i j))

theorem kernel_psd [Fintype Ω] [Fintype V] [Fintype I]
    {w : Ω → ℝ} (hw : ∀ o, 0 ≤ w o) (s : Ω → Solutions V k) (u : I → UnitInterval) :
    (kernel w s u).PosSemidef := by
  have h := dotMean_psd (w := fun p : Ω × Fin k => w p.1) (fun p => hw p.1)
    (fun p => feature (s p.1) u p.2)
  convert h using 1
  ext i j
  simp only [kernel,dotMean,Matrix.of_apply,Fintype.sum_prod_type,shared,average,mul_sum]

theorem kernel_mem [Fintype Ω] (hk : 2 ≤ k) {w : Ω → ℝ} (hw : ∀ o, 0 ≤ w o)
    (s : Ω → Solutions V k) (u : I → UnitInterval) (i j : V ⊕ I) :
    kernel w s u i j ∈ Icc (0:ℝ) (average w s survives) :=
  ⟨sum_nonneg (fun o _ => mul_nonneg (hw o) (shared_bounds hk (s o) u i j).1),
    sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (shared_bounds hk (s o) u i j).2 (hw o))⟩
end Response.ER
