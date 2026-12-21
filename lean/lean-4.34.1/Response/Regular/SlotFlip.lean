module

public import Response.Regular.SlotSign
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def flip (d : ℕ) (H : A → A → ℝ) : Matrix (A × A) (A × A) ℝ :=
  of fun a b => if b = a.swap then (d*H a.1 a.2)⁻¹ else 0

theorem flip_sum {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (a b c e : ℝ) :
    let u := (√(2*d*h))⁻¹
    u*(a+b)*(u*(c+e)) - u*(a-b)*(u*(c-e)) =
      a*e*(d*h)⁻¹ + b*c*(d*h)⁻¹ := by
  intro u
  have t : u^2 = (2*d*h)⁻¹ := by unfold u; rw [inv_pow,sq_sqrt (by positivity)]
  calc
    _ = u^2 * 2 * (a*e+b*c) := by ring
    _ = _ := by rw [t]; field_simp

include g in
theorem flip_eq (sym : ∀ a b, H a b = H b a) (l : Lone H o) :
    (rotate (n+1) H o)ᴴ * reversal (Option (Dir H)) * rotate (n+1) H o =
      flip (n+1) H := by
  ext a b
  let F := fun w : A × A => (if a = w then (1:ℝ) else 0) *
    (if b = w.swap then 1 else 0) * (((n+1:ℕ):ℝ)*H w.1 w.2)⁻¹
  have e : (∑ w, F w) = flip (n+1) H a b := by
    rw [sum_eq_single a (fun w _ ne => by simp [F,Ne.symm ne]) (by simp)]
    simp [F,flip,ite_mul]
  rw [← e,oriented_sum g sym l F (by intro w h; simp [F,h]),signed]
  apply congrArg₂ (· + ·)
  · simp only [rotate,of_apply]
    have h := l.1
    unfold F
    simp only [Prod.swap_prod_mk]
    rw [mul_mul_mul_comm,← sq,inv_pow,sq_sqrt (by positivity)]
    ring
  · refine sum_congr rfl fun i _ => ?_
    simp only [rotate,of_apply,unit,F,Prod.swap_swap,Prod.fst_swap,Prod.snd_swap,
      sym (edge H i).2 (edge H i).1]
    exact flip_sum (by positivity) (edge_wt H i) _ _ _ _

end Response.Regular.Slot
