module

public import Response.SAT.Front
public import Response.SAT.Analytic
@[expose] public section
open Complex
noncomputable section
namespace Response.SAT.Disk

variable {a b u v x y : ℝ} {p : ℂ}

def dn (a b : ℂ) (u x : ℝ) := b+a*(1-b)*(u*x)
def wing (a b : ℂ) (u v x y : ℝ) :=
  ratio (a*(1-b)*b) (dn a b u x) (dn a b v y)
def kernel (a b : ℂ) (u v x y : ℝ) :=
  posTest a b u v x y + wing a b u v x y

theorem wing_eq (a b : ℂ) (hb : b ≠ 0) (u v x y : ℝ) :
    wing a b u v x y = negTest (a*(b⁻¹-1)) u v x y := by
  have he (u x : ℝ) : dn a b u x = b*(1+a*(b⁻¹-1)*↑(u*x)) := by
    unfold dn
    push_cast
    field_simp
  rw [wing,he,he,negTest,ratio,ratio]
  simp only [div_eq_mul_inv,mul_inv,mul_pow,← inv_pow]
  field_simp
  <;> ring

def elem (r t : ℝ) (p : ℂ) := (r:ℂ)+t*(1-p)

theorem elem_ne {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hp : ‖p‖ ≤ 1) :
    elem r t p ≠ 0 := by
  have hh : 0 < (elem r t p).re := by
    simp only [elem,add_re,ofReal_re,mul_re,sub_re,one_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_pos_of_nonneg hr
      (mul_nonneg ht (sub_nonneg.mpr ((re_le_norm p).trans hp)))
  exact fun h => by rw [h,zero_re] at hh; exact lt_irrefl _ hh

theorem dc_ne (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ ≤ 1) :
    dc ((a:ℂ)*(1-p)) b u x ≠ 0 := by
  have he : dc ((a:ℂ)*(1-p)) b u x = elem (b*x) (a*u*(1-b*x)) p := by
    unfold dc elem; push_cast; ring
  rw [he]
  exact elem_ne (times_mem hb hx).1
    (mul_nonneg (times_mem ha hu).1.le (sub_nonneg.mpr (times_mem hb hx).2)) hp

theorem dc_swap (a b : ℂ) (u x : ℝ) : dc a b u x = dc b a x u := by unfold dc; ring

theorem dn_left (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ ≤ 1) :
    dn ((a:ℂ)*(1-p)) b u x ≠ 0 := by
  have he : dn ((a:ℂ)*(1-p)) b u x = elem b (a*(1-b)*(u*x)) p := by
    unfold dn elem; push_cast; ring
  rw [he]
  exact elem_ne hb.1 (mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr hb.2))
    (times_mem hu hx).1.le) hp

theorem dn_right (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ ≤ 1) :
    dn a ((b:ℂ)*(1-p)) u x ≠ 0 := by
  have he : dn a ((b:ℂ)*(1-p)) u x = elem (a*(u*x)) (b*(1-a*(u*x))) p := by
    unfold dn elem; push_cast; ring
  rw [he]
  have h := times_mem ha (times_mem hu hx)
  exact elem_ne h.1 (mul_nonneg hb.1.le (sub_nonneg.mpr h.2)) hp

theorem ratio_at {z x y : ℂ → ℂ}
    (hx : x p ≠ 0) (hy : y p ≠ 0)
    (hz' : AnalyticAt ℂ z p) (hx' : AnalyticAt ℂ x p) (hy' : AnalyticAt ℂ y p) :
    AnalyticAt ℂ (fun t => ratio (z t) (x t) (y t)) p :=
  (hz'.pow 2).div ((hx'.pow 3).mul hy') (mul_ne_zero (pow_ne_zero _ hx) hy)

theorem kernel_at {A B : ℂ → ℂ}
    (h₁ : dc (A p) (B p) u x ≠ 0) (h₂ : dc (A p) (B p) v y ≠ 0)
    (h₃ : dn (A p) (B p) u x ≠ 0) (h₄ : dn (A p) (B p) v y ≠ 0)
    (hA : AnalyticAt ℂ A p) (hB : AnalyticAt ℂ B p) :
    AnalyticAt ℂ (fun z => kernel (A z) (B z) u v x y) p := by
  have hc : AnalyticAt ℂ (fun z => posTest (A z) (B z) u v x y) p := by
    refine ratio_at (z := fun z => A z*B z)
      (x := fun z => dc (A z) (B z) u x) (y := fun z => dc (A z) (B z) v y)
      h₁ h₂ (hA.mul hB) ?_ ?_ <;> unfold dc <;> fun_prop
  have hd : AnalyticAt ℂ (fun z => wing (A z) (B z) u v x y) p := by
    refine ratio_at (z := fun z => A z*(1-B z)*B z)
      (x := fun z => dn (A z) (B z) u x) (y := fun z => dn (A z) (B z) v y)
      h₃ h₄ (by fun_prop) ?_ ?_ <;> unfold dn <;> fun_prop
  exact hc.add hd
end Response.SAT.Disk
