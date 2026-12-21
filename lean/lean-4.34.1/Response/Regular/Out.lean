module

public import Response.Regular.SquaresLimit
public import Response.Regular.LowUnique
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype B] [Fintype Ω] {d : ℕ}

def out (H : B → B → ℝ) (a : B) := ∑ b, H a b

def productTable (J : B → B → ℝ) (μ : B → ℝ) (a b : B) :=
  J a b * (μ a * μ b)

def edgeFactor (J H : B → B → ℝ) (μ : B → ℝ) (a b : B) :=
  J a b * (out H a * μ b)

theorem used_entry [DecidableEq B] {ν : Ω → ℝ} {ports : Ω → Fin d → B × B}
    {H : B → B → ℝ} (law : PortLaw ν ports H) (n : ∀ x, 0 ≤ ν x)
    (hd : 0 < (d:ℝ)) {x : Ω} (hx : 0 < ν x) (i : Fin d) :
    0 < H (ports x i).1 (ports x i).2 := by
  apply pos_of_mul_pos_right _ hd.le
  rw [← table_entry law]
  refine lt_of_lt_of_le (mul_pos hx ?_) (Finset.single_le_sum
    (f:=fun y => ν y * siteCount ports (ports x i).1 (ports x i).2 y)
    (fun y _ => mul_nonneg (n y) (site_count_nonneg _ _ _)) (Finset.mem_univ x))
  unfold siteCount
  exact Finset.sum_pos' (fun j _ => by split <;> norm_num) ⟨i,Finset.mem_univ _,by simp⟩

theorem out_bound {H : B → B → ℝ} (pos : ∀ a b, 0 ≤ H a b) (a b : B) :
    H a b ≤ out H a :=
  Finset.single_le_sum (f:=H a) (fun j _ => pos a j) (Finset.mem_univ b)

theorem out_nn {H : B → B → ℝ} (pos : ∀ a b, 0 ≤ H a b) (a : B) : 0 ≤ out H a :=
  Finset.sum_nonneg fun b _ => pos a b

theorem product_row_cap {H J : B → B → ℝ}
    (pos : ∀ a b, 0 ≤ H a b) (unit : ∑ a, ∑ b, H a b = 1)
    (cap : ∀ a b, J a b ≤ 2) (a : B) :
    (∑ b, productTable J (out H) a b) ≤ 2 * out H a := by
  have u : ∑ b, out H b = 1 := unit
  calc
    _ ≤ ∑ b, 2 * (out H a * out H b) := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (cap a b) (mul_nonneg (out_nn pos _) (out_nn pos _))
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum,u,mul_one]

theorem product_domination {H J : B → B → ℝ}
    (pos : ∀ a b, 0 ≤ H a b) (sym : ∀ a b, H a b = H b a)
    (jp : ∀ a b, 0 ≤ J a b)
    (support : ∀ a b, 0 < H a b → 1/4 ≤ J a b) (a b : B) :
    out H a * H a b ≤ 4 * productTable J (out H) a b := by
  have s := out_nn pos a
  have t := out_nn pos b
  have u := (sym a b).trans_le (out_bound pos b a)
  rcases (pos a b).eq_or_lt with e | h
  · rw [← e,mul_zero]
    unfold productTable
    have := jp a b
    positivity
  · refine (mul_le_mul_of_nonneg_left u s).trans ?_
    unfold productTable
    nlinarith only [mul_le_mul_of_nonneg_right (support a b h) (mul_nonneg s t)]

theorem edge_factorization {H J : B → B → ℝ} {μ : B → ℝ}
    (sym : ∀ a b, J a b = J b a) (a b : B) :
    edgeFactor J H μ a b * edgeFactor J H μ b a =
      productTable J (out H) a b * productTable J μ a b := by
  unfold edgeFactor productTable
  rw [sym b a]; ring

end Response.Regular
