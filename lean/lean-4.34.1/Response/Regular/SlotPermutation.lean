module

public import Response.Regular.SlotReorder
public import Response.Regular.SlotAverage
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C]

def singlePort (x : GoodWord C (n+1)) := portPair x.val

theorem two_perm (p : ℝ) (a b : Option C × Option C) (i j k l : Fin (n+1))
    (h : i ≠ j) (e : k ≠ l) :
    two singlePort (fun x => starLaw p x.val) a b i j =
      two singlePort (fun x => starLaw p x.val) a b k l := by
  let σ := Equiv.swap i k
  let τ := σ.trans (Equiv.swap (σ j) l)
  have f : σ i = k := Equiv.swap_apply_left _ _
  have g : k ≠ σ j := f ▸ σ.injective.ne h
  have u : τ i = k := by rw [Equiv.trans_apply,f,Equiv.swap_apply_of_ne_of_ne g e]
  have v : τ j = l := Equiv.swap_apply_left _ _
  unfold two
  conv_lhs => rw [← Equiv.sum_comp (shuffle τ)]
  refine sum_congr rfl fun x _ => ?_
  simp only [weight_perm]
  simp only [singlePort,hit,show (shuffle τ x).val = x.val ∘ τ from rfl,signal_perm,u,v]
  rfl

theorem single_pairs (p : ℝ) (a b : Option C × Option C) (i j : Fin (n+1)) (h : i ≠ j) :
    pairs (singlePort (n:=n)) (fun x => starLaw p x.val) a b =
      ((n+1:ℕ):ℝ)*n*two singlePort (fun x => starLaw p x.val) a b i j :=
  averaged _ _ _ _ fun k l ne => two_perm p a b k l i j ne h

end Response.Regular.Slot
