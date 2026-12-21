module

public import Response.ER.Compare
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {V I Ω Γ : Type} {k : ℕ}

/-- The law of the whole surviving set, allowing a scalar multiplier
through a subprobability weight. -/
@[ext] structure Ensemble (V : Type) (k : ℕ) where
  run : (Solutions V k → ℝ) → ℝ
  rep : ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (s : Ω → Solutions V k),
    (∀ o, 0 ≤ w o) ∧ ∑ o, w o ≤ 1 ∧ run = average w s

structure Trial (V : Type) (k : ℕ) (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a ≤ 1
  keep : Ω → (V → Fin k) → Prop

open scoped Classical in
def restrictBy [Fintype Ω] (T : Trial V k Ω) (a : Ω) (s : Solutions V k) :=
  s.filter (T.keep a)

def advance [Fintype Ω] (T : Trial V k Ω) (E : Ensemble V k) : Ensemble V k where
  run f := E.run fun s => ∑ a, T.mass a * f (restrictBy T a s)
  rep := by
    obtain ⟨Γ,h,w,s,hw,hs,he⟩ := E.rep
    let _ := h
    refine ⟨Γ × Ω,inferInstance,fun x => w x.1 * T.mass x.2,
      fun x => restrictBy T x.2 (s x.1),fun x => mul_nonneg (hw _) (T.nonneg _),?_,?_⟩
    · rw [Fintype.sum_prod_type]
      apply le_trans _ hs
      exact sum_le_sum (fun i _ => by simp only [← mul_sum];exact mul_le_of_le_one_right (hw i) T.total)
    · funext f
      simp only [he,average,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem advance_comm [Fintype Ω] [Fintype Γ] (T : Trial V k Ω) (U : Trial V k Γ)
    (E : Ensemble V k) : advance T (advance U E) = advance U (advance T E) := by
  classical
  have he (a : Ω) (b : Γ) (s : Solutions V k) :
      restrictBy T a (restrictBy U b s) = restrictBy U b (restrictBy T a s) := by
    ext σ
    simp [restrictBy,and_left_comm,and_comm]
  have eq : (advance T (advance U E)).run = (advance U (advance T E)).run := by
    funext f
    simp only [advance]
    congr 1
    funext s
    simp only [mul_sum,he]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _
  exact Ensemble.ext eq

def initial (s : Solutions V k) : Ensemble V k where
  run f := f s
  rep := ⟨Unit,inferInstance,fun _ => 1,fun _ => s,fun _ => zero_le_one,by simp,by
    funext f; simp [average]⟩

def survival (m : ℕ) (E : Ensemble V k) := (E.run survives) ^ (alpha m)

theorem survival_mem (m : ℕ) (E : Ensemble V k) : survival m E ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨Γ,h,w,s,hw,hs,he⟩ := E.rep
  let _ := h
  unfold survival
  rw [he]
  have ha : 0 ≤ average w s survives :=
    sum_nonneg fun o _ => mul_nonneg (hw o) (survives_mem _).1
  have hb : average w s survives ≤ 1 := le_trans
    (sum_le_sum fun o _ => mul_le_of_le_one_right (hw o) (survives_mem _).2) hs
  exact ⟨rpow_nonneg ha _,rpow_le_one ha hb (alpha_pos m).le⟩

def edgeTrial (k : ℕ) (i j : V) : Trial V k Unit where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp
  keep _ σ := σ i ≠ σ j

def unary (hk : 2 ≤ k) (i : V) (x : UnitInterval) : Trial V k (Option (Fin k)) where
  mass a := match a with
    | none => x.val
    | some _ => (1-x.val)/k
  nonneg a := by
    cases a
    · exact x.property.1
    · exact div_nonneg (sub_nonneg.mpr x.property.2) (Nat.cast_nonneg k)
  total := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    simp only [Fintype.sum_option,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hp.ne']
    linarith
  keep a σ := match a with
    | none => True
    | some c => σ i ≠ c

def scalarTrial (V : Type) (hk : 2 ≤ k) (x y : UnitInterval) : Trial V k Unit where
  mass _ := q k x y
  nonneg _ := (q_pos hk x y).le
  total := by
    simp only [Fintype.sum_unique]
    exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr x.property.2)
      (sub_nonneg.mpr y.property.2)) (Nat.cast_nonneg _))
  keep _ _ := True

end Response.ER
