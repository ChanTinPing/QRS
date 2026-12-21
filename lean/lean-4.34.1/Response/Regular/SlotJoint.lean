module

public import Response.Regular.SlotPermutation
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C]

def interchange (C : Type) : (Labels C × Labels C) ≃ (Labels C × Labels C) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem hit_double (a : Labels C × Labels C) (i : Fin (n+1)) (x : TwoWords C n) :
    hit wordPorts a i x =
      hit singlePort (interchange C a).1 i x.1 * hit singlePort (interchange C a).2 i x.2 := by
  have e : wordPorts x i = a ↔ singlePort x.1 i = (interchange C a).1 ∧
      singlePort x.2 i = (interchange C a).2 := by
    rw [← (interchange C).injective.eq_iff]
    exact Prod.ext_iff
  simp [hit,e,ite_and]
  split_ifs <;> rfl

theorem two_double (p : ℝ) (a b : Labels C × Labels C) (i j : Fin (n+1)) :
    let T := fun a b => two (singlePort (C:=C)) (fun x => starLaw p x.val) a b i j
    two wordPorts (pairedLaw p) a b i j =
      T (interchange C a).1 (interchange C b).1 * T (interchange C a).2 (interchange C b).2 := by
  intro T
  unfold T two
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hit_double,hit_double,pairedLaw]
  ring

theorem joint (p : ℝ) (a b : Labels C × Labels C) (i j : Fin (n+1)) (h : i ≠ j) :
    let T := fun a b => two (singlePort (C:=C)) (fun x => starLaw p x.val) a b i j
    pairs (wordPorts (d:=n)) (pairedLaw p) a b = ((n+1:ℕ):ℝ)*n*
      (T (interchange C a).1 (interchange C b).1 * T (interchange C a).2 (interchange C b).2) := by
  intro T
  apply averaged
  intro s t e
  rw [two_double]
  dsimp only [T]
  rw [two_perm p _ _ s t i j e h,two_perm p _ _ s t i j e h]

end Response.Regular.Slot
