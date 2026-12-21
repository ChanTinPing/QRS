module

public import Response.SAT.GData
public import Response.SAT.GAlter
@[expose] public section
noncomputable section
namespace Response.SAT.Disk.Geo
variable {i : ℕ} {x y z : ℕ × ℕ}

theorem up (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/d ≤ ↑(n/d+1:ℕ) := by
  rw [div_le_iff₀ (by positivity)]
  have hx : n ≤ (n/d+1)*d := by linarith [Nat.div_add_mod n d,Nat.mod_lt n hd]
  exact_mod_cast hx

theorem atom_formula {a b t s : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : a ≤ s)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (i : ℕ) :
    row i (t/100) (a/s) (b/s) =
      let D := 100*a*s+(s-a)*t*b
      100*a*b/D * (a*(100*s-t*b)/D)^i := by
  have hh : 0 < 100*a*s+(s-a)*t*b := by have := sub_nonneg.mpr hu; positivity
  have hp : 0 < a/s+(1-a/s)*(t/100)*(b/s) := by
    have := sub_nonneg.mpr ((div_le_one hs).mpr hu)
    positivity
  unfold row
  apply congrArg₂ (· * ·)
  · field_simp
  congr 1
  field_simp

def price (n : ℕ) (x : ℕ × ℕ) := (x.2:ℝ)/n
def pt (n : ℕ) (x : ℕ × ℕ) := (x.1:ℝ)/n

theorem ceil_bound (hx : x ∈ arms) (hy : y ∈ arms) (hz : z ∈ probes) (i : ℕ) :
    price 10000 z * (price scale x * (price scale y *
      row i (pt 100 z) (pt scale x) (pt scale y))) ≤ (ceiling i x y z:ℝ)/unit := by
  have hs : 0 < scale := by decide
  have hu : 0 < unit := by decide
  obtain ⟨ha,hb⟩ := arms_ok.2 x hx
  have ht := Nat.mul_le_mul (probes_ok.2 z hz) (arms_ok.2 y hy).2
  let D := 100*x.1*scale+(scale-x.1)*z.1*y.1
  let R := x.1*(100*scale-z.1*y.1)
  have hd : 0 < D := by unfold D; positivity
  have he := up (x.2*y.2*z.2*100*x.1*y.1*unit*R^i) (scale^2*10000*D*D^i) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ he
  unfold pt price
  push_cast
  rw [atom_formula (by positivity) (by positivity) (by exact_mod_cast hb) (by positivity)
    (by positivity)]
  have heq : (D:ℝ) = 100*x.1*(scale:ℝ)+(scale-(x.1:ℝ))*z.1*y.1 := by
    unfold D; rw [Nat.cast_add]; push_cast [Nat.cast_sub hb]; ring
  have hf : (R:ℝ) = x.1*(100*(scale:ℝ)-z.1*y.1) := by
    unfold R; push_cast [Nat.cast_sub ht]; ring
  dsimp only
  rw [← heq,← hf,div_pow]
  exact le_of_eq (by field_simp)

end Response.SAT.Disk.Geo
