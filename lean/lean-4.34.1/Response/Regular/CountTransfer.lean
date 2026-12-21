module

public import Response.Regular.HardOutSmall
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

def wildCount (a : Labels C) : ℝ :=
  (if a.1 = none then 1 else 0) + (if a.2 = none then 1 else 0)

omit [Fintype C] in
theorem count_mask (a b : Labels C) (u : Bool × Bool) :
    wildCount b - (if b = a then 1 else 0) ≤
    wildCount (mask b u) - (if mask b u = a then 1 else 0) := by
  by_cases h : mask b u = b
  · rw [h]
  have e : wildCount b + 1 ≤ wildCount (mask b u) := by
    rcases b with ⟨x,y⟩
    rcases u with ⟨s,t⟩
    cases s <;> cases t <;> cases x <;> cases y <;> simp [mask] at h <;> norm_num [mask,wildCount]
  split <;> split <;> linarith

theorem count_transfer (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x)
    (a : Labels C) :
    out H a + (∑ x, ν x * wildCount (centres x)) ≤
      fiber centres ν a + ∑ b, out H b * wildCount b := by
  let f := fun b : Labels C => wildCount b - (if b = a then 1 else 0)
  have pt (x : TwoWords C d) (i : Fin (d+1)) :
      f (centres x) ≤ f (wordPorts x i).1 := by
    unfold wordPorts centres
    rw [paired_mask _ _ x.1.property x.2.property]
    exact count_mask _ _ _
  have g (x : TwoWords C d) :
      ((d+1:ℕ):ℝ)*(ν x * f (centres x)) ≤ ν x * ∑ i, f (wordPorts x i).1 := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pos x)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pt x i)
  have e := Finset.sum_le_sum (s:=Finset.univ) fun x _ => g x
  rw [← Finset.mul_sum,law (fun b _ => f b)] at e
  have u := le_of_mul_le_mul_left e (by positivity : 0 < ((d+1:ℕ):ℝ))
  simp only [← Finset.sum_mul] at u
  have eq : (∑ b, out H b*f b) = (∑ b, out H b*wildCount b)-out H a := by
    simp [f,mul_sub,Finset.sum_sub_distrib]
  have eq' : (∑ x, ν x*f (centres x)) = (∑ x, ν x*wildCount (centres x))-fiber centres ν a := by
    simp [f,mul_sub,Finset.sum_sub_distrib,fiber]
  rw [eq'] at u
  linarith only [u.trans_eq eq]

end Response.Regular
