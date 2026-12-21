module

public import Response.Cube.Propagate
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
open Spine

variable {d n m k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ}

def tags (r : Route d n m k) (b : RowData d n m) (t : ℝ) :=
  Finset.univ.filter fun j => r.test j b.slots ∈ triple d r.depth t

def fee (x : K → ℝ) (B : W → RowData d n m) (t : ℝ) (e : W) (r : Route d n m k) : ℝ :=
  if Reach x B e r then 1 + 3 * ((tags r (B e) t).card:ℝ) else 0

def layer (hd : 4 ≤ d) (hm : d-2 ≤ m) (x : K → ℝ) (B : W → RowData d n m) (t : ℝ)
    (k : ℕ) : ℝ :=
  if h : k ≤ n then ∑ e : W, ∑ i : Code d k, fee x B t e (Route.build hd hm h i) else 0

def fuel (hd : 4 ≤ d) (hm : d-2 ≤ m) (x : K → ℝ) (B : W → RowData d n m) (t : ℝ) :=
  ∑ k ∈ Finset.range (n+1), layer hd hm x B t k

theorem fee_nn (x : K → ℝ) (B : W → RowData d n m) (t : ℝ) (e : W) (r : Route d n m k) :
    0 ≤ fee x B t e r := by
  unfold fee
  split <;> positivity

theorem layer_nn (hd : 4 ≤ d) (hm : d-2 ≤ m) (x : K → ℝ) (B : W → RowData d n m) (t : ℝ)
    (k : ℕ) : 0 ≤ layer hd hm x B t k := by
  unfold layer
  split
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => fee_nn _ _ _ _ _
  · exact le_rfl

def codeHead (upper : m+1 ≤ d) (j : Fin (m+1)) (i a : Fin 3) (c : Code d k) :
    Code d (k+1) := Fin.cons (j.castLE upper,i,a) c

theorem idx_cast (hm : 0 < m) (upper : m ≤ d) (j : Fin m) :
    Route.idx hm (j.castLE upper) = j := by
  simp [Route.idx,j.isLt]

theorem step_build (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d) (h : k ≤ n)
    (j : Fin (m+1)) (i a : Fin 3) (c : Code d k) :
    Route.build hd hm (Nat.succ_le_succ h) (codeHead upper j i a c) =
      (Route.build hd le_rfl h c).next hm j i a := by
  simp [Route.build,codeHead,idx_cast]

theorem step_fee (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d) (h : k ≤ n)
    {B : W → RowData d (n+1) (m+1)} {q : EventSlot d} {L : kids q → RowData d n (d-2)}
    (g : Descent B x q L) {ρ : Ranking K} (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    {F : Finset (EventSlot d)} {ω : Outcome d}
    (cursor : Cursor ρ B t ω F) (mem : q ∈ F)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j))
    (e : kids q) (c : Code d k) :
    let a : kids q := ⟨lastKid ρ q,last_mem ρ q⟩
    fee x L t e (Route.build hd le_rfl h c) ≤
      fee x B t ⟨q.1,g.owner⟩ (Route.build hd hm (Nat.succ_le_succ h)
        (codeHead upper g.idx (g.label e) (g.label a) c)) := by
  intro a
  rw [step_build]
  let r := Route.build hd le_rfl h c
  by_cases vis : Reach x L e r
  · have up := g.propagate ord known ready cursor mem first hm e vis
    unfold fee
    rw [ite_eq_left vis,ite_eq_left up]
    unfold tags
    rw [g.rows]
    exact le_rfl
  · rw [fee,ite_eq_right vis]
    exact fee_nn _ _ _ _ _

theorem sum_inject {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (u : α → ℝ) (v : β → ℝ)
    (nn : ∀ y, 0 ≤ v y) (le : ∀ x, u x ≤ v (f x)) : ∑ x, u x ≤ ∑ y, v y := by
  calc
    _ ≤ ∑ x, v (f x) := Finset.sum_le_sum (fun x _ => le x)
    _ = ∑ y ∈ Finset.univ.image f, v y := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => nn y)

end Response.Cube.Ideal.Clock
