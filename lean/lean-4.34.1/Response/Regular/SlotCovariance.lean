module

public import Response.Regular.SlotSylvester
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def counts (f : X → Fin (n+1) → A × A) (a : A × A) (x : X) :=
  siteCount f a.1 a.2 x

def moments (f : X → Fin (n+1) → A × A) (p : X → ℝ) (a b : A × A) :=
  ∑ x, p x * counts f a x * counts f b x

def pairs (f : X → Fin (n+1) → A × A) (p : X → ℝ) (a b : A × A) :=
  ∑ x, p x * counts f a x * (counts f b x - if a = b then 1 else 0)

include g

theorem single (a : A × A) : (∑ x, p x * counts f a x) = ((n+1:ℕ):ℝ)*H a.1 a.2 :=
  table_entry g.law _ _

theorem factorial (a b : A × A) :
    pairs f p a b = moments f p a b - baseline (n+1) H a b := by
  simp only [pairs,mul_sub,sum_sub_distrib,← sum_mul,single g,moments,baseline,diagonal_apply]
  by_cases e : a = b <;> simp [e]

open scoped Classical

theorem covariance (a b : A × A) :
    correction f p H a b =
      pairs f p a b - ((n+1:ℕ):ℝ)*H a.1 a.2 * (((n+1:ℕ):ℝ)*H b.1 b.2) := by
  let d := ((n+1:ℕ):ℝ)
  let u := d*H a.1 a.2
  let v := d*H b.1 b.2
  have e (x) : raw f H a x * p x * raw f H b x =
      p x * counts f a x * counts f b x - p x * counts f a x * v -
      p x * counts f b x * u + p x * (u*v) := by
    simp only [raw,of_apply,Mesh.centred,u,v,d,counts]
    ring
  rw [correction,Matrix.sub_apply,Matrix.mul_apply,factorial g]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial,e,sum_add_distrib,
    sum_sub_distrib,← sum_mul,single g,g.norm]
  unfold moments u v d
  ring

end Response.Regular.Slot
