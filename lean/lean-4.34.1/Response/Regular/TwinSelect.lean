module

public import Response.Regular.TwinMenus
@[expose] public section

open Finset Equiv Response.ER Response.ER.Warning Response.ER.Balance
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type}

theorem first_mean [Fintype V] [DecidableEq V] [Fintype C]
    {G : Net S V} {m : S → Option C} (D : (v : V) → Bool → Menu G m v)
    (f : T → V → C → ℝ) (t : T) (v : V) :
    mean (fun z : (i : V) → Perm (Menu G m i) =>
      pairMean f (fun w b => (z w (D w b)).val) t v) = listMean G m f t v := by
  let z := fun b => fun x : (i : V) → Perm (Menu G m i) => f t v (x v (D v b)).val
  have e : mean (fun x => (z false x + z true x)/2) = (mean (z false)+mean (z true))/2 := by
    unfold mean
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    ring
  refine e.trans ?_
  unfold z
  rw [uniform_choice,uniform_choice]
  ring

theorem select_pair [Fintype V] [DecidableEq V] [Fintype C] [Fintype T]
    {G : Net S V} {m : S → Option C} {h : V → Option C}
    (H : G.Valid m h) (g : V → L) (f : T → V → C → ℝ)
    (hf : ∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ)
    (cost : 2 * Fintype.card T * ∑ v, ((Net.block g v).card:ℝ) ≤ δ^2) :
    ∃ D, TwoChoices G m h D ∧ ∀ t, |∑ v, (pairMean f D t v - listMean G m f t v)| ≤ δ := by
  obtain ⟨D,ne⟩ := starting_pair H
  let X := (v : V) → Perm (Menu G m v)
  let pair := fun z : X => fun w b => (z w (D w b)).val
  let F := fun t v z => pairMean f (pair z) t v
  have bound (t v z) : F t v z ∈ Set.Icc (0:ℝ) 1 := by
    have a := hf t v (pair z v false)
    have b := hf t v (pair z v true)
    unfold F pairMean
    exact ⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩
  have eq (t v) (z z' : X) (e : z v = z' v) : F t v z = F t v z' := by
    simp [F,pair,pairMean,e]
  have c := independent_half g id (fun v w e => congrArg g e.symm) F bound eq hd cost
  have pos : 0 < Fintype.card X := Fintype.card_pos
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le c))
  refine ⟨pair z,⟨fun v b => (z v (D v b)).property,fun v hv h => ne v hv
    ((z v).injective (Subtype.ext h))⟩,?_⟩
  intro t
  have e (v) : mean (F t v) = listMean G m f t v := first_mean D f t v
  have r := (mem_filter.mp hz).2 t
  simp only [centered,e] at r
  exact r

end Response.Regular.Twin
