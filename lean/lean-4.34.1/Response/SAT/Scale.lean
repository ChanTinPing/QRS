module

public import Response.SAT.Real
@[expose] public section
open Finset
noncomputable section
namespace Response.SAT.Disk
variable {ι : Type} [Fintype ι]
variable {c u v : ι → ℝ} {a b k : ℝ}

theorem join_pos {x y : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    0 < join x y := by
  unfold join
  linarith [mul_le_of_le_one_left hy.1.le hx.2,hx.1]

def stdNorm (c u v : ι → ℝ) := pair c c (fun i j => std (u i) (v i) (u j) (v j))
def auxNorm (c u v : ι → ℝ) := pair c c (fun i j => aux (u i) (v i) (u j) (v j))

theorem std_eq (u v x y : ℝ) : std u v x y = 1/(join u x ^ 3 * join v y) := by
  simp only [std,div_eq_mul_inv,mul_inv,← inv_pow]
  ring

theorem aux_eq (u v x y : ℝ) : aux u v x y = 1/((u+x)^3*(v+y)) := by
  simp only [aux,div_eq_mul_inv,mul_inv,← inv_pow]
  ring

theorem aux_le (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v) :
    auxNorm c u v ≤ stdNorm c u v := by
  apply pair_mono hc hc
  intro i j
  rw [std_eq,aux_eq]
  have hx := join_pos (hu i) (hu j)
  have hy := join_pos (hv i) (hv j)
  apply one_div_le_one_div_of_le (by positivity)
  have hk {w : ι → ℝ} (hw : InRange w) :
      join (w i) (w j) ≤ w i+w j := sub_le_self _ (mul_nonneg (hw i).1.le (hw j).1.le)
  exact mul_le_mul (pow_le_pow_left₀ hx.le (hk hu) _) (hk hv) hy.le
    (pow_nonneg (hx.le.trans (hk hu)) _)

omit [Fintype ι] in
theorem InRange.mul (hu : InRange u) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    InRange (fun i => a*u i) := fun i =>
  ⟨mul_pos ha.1 (hu i).1,(mul_le_of_le_one_right ha.1.le (hu i).2).trans ha.2⟩

theorem scaled_le (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    stdNorm (fun i => c i*a^2) (fun i => a*u i) (fun i => a*v i) ≤ stdNorm c u v := by
  unfold stdNorm pair
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hx := join_pos (hu i) (hu j)
  have hy := join_pos (hv i) (hv j)
  have hk {w : ι → ℝ} (hw : InRange w) :
      a*join (w i) (w j) ≤ join (a*w i) (a*w j) := by
    unfold join
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2))
      (hw i).1.le) (hw j).1.le]
  have hd := mul_le_mul (pow_le_pow_left₀ (mul_pos ha.1 hx).le (hk hu) 3)
    (hk hv) (mul_pos ha.1 hy).le (pow_nonneg ((mul_pos ha.1 hx).le.trans (hk hu)) _)
  have hp := ha.1
  simp only [std_eq]
  apply le_trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (show 0 < (a*join (u i) (u j))^3*(a*join (v i) (v j)) by positivity) hd)
    (mul_nonneg (mul_nonneg (hc i) (sq_nonneg _)) (mul_nonneg (hc j) (sq_nonneg _))))
  apply le_of_eq
  field_simp
  <;> ring
def forward (a b u v x y : ℝ) :=
  (a*b)^2 / (join (a*u) (b*x) ^ 3 * join (a*v) (b*y))
def backward (k u v x y : ℝ) := k^2 / ((1+k*u*x)^3 * (1+k*v*y))

omit [Fintype ι] in
theorem InRange.merge {x : ι → ℝ} (hu : InRange u) (hx : InRange x) :
    InRange (Sum.elim u x) := by
  rintro (i|i)
  · exact hu i
  exact hx i

theorem forward_le (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    pair c c (fun i j => forward a b (u i) (v i) (u j) (v j)) ≤ stdNorm c u v := by
  have hh := cross std_sym (std_pos ((hu.mul ha).merge (hu.mul hb))
    ((hv.mul ha).merge (hv.mul hb))) (fun i => c i*a^2) (fun i => c i*b^2)
  have he : pair c c (fun i j => forward a b (u i) (v i) (u j) (v j)) =
      pair (fun i => c i*a^2) (fun i => c i*b^2)
        (fun i j => std (a*u i) (a*v i) (b*u j) (b*v j)) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [forward,std_eq]
    ring
  rw [he]
  unfold stdNorm
  have hl := scaled_le hc hu hv ha
  have hr := scaled_le hc hu hv hb
  unfold stdNorm at hl hr
  linarith only [hh,hl,hr]

def invChange (k u : ℝ) := 1/(k*u)
def weight (k u v : ℝ) := 1/(k^2*u^3*v)

theorem inv_self {u v x y : ℝ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) :
    weight k u v * weight k x y *
      aux (invChange k u) (invChange k v) (invChange k x) (invChange k y) =
      aux u v x y := by
  rw [aux_eq,aux_eq]
  unfold invChange weight
  field_simp
  <;> ring

theorem inv_cross {u v x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    weight k x y * aux u v (invChange k x) (invChange k y) = backward k u v x y := by
  have he (r : ℝ) {t : ℝ} (ht : 0 < t) :
      r+invChange k t = (1+k*r*t)/(k*t) := by unfold invChange; field_simp; ring
  rw [aux_eq,he _ hx,he _ hy]
  simp only [weight,backward,div_eq_mul_inv,mul_inv,← inv_pow,inv_inv]
  field_simp
  <;> ring
end Response.SAT.Disk

