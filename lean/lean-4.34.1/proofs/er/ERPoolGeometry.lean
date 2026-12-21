module

public import ERPortMatrix
public import ERPoolData
@[expose] public section

/-! The state of an oriented port consists of its matching tag and
the entire missing list of its star. This suffices both for traversing
a residual edge and for taking a further ordered port of the star. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical

abbrev Mark (A : Type) (k : ℕ) := A × Finset (Fin k)

variable {V A : Type} [DecidableEq V] {m k : ℕ}

def overlap (a b : Mark A k) : Prop :=
  2 ≤ a.2.card ∧ 2 ≤ b.2.card ∧ ∃ c ∈ a.2, c ∈ b.2

def ink (w : PairWord V m) (t : Slots m → PortPool.Letter A k) (x : Slots m) :
    Mark A k :=
  ((t x).tag,missingList w (fun y => (t y).incoming) (w x))

variable {d : ℝ} {l i : ℕ} (z : I d l i → Z l) (t : I d l i → Tape l A k)

def names := starNames (K:=fun _ => l) (d:=d) (i:=i) z

theorem names_slot (j : I d l i) (x : Slots (B l)) :
    names z (slots d l i (j,x)) = (j,block (z j) x) := by
  simp [names,starNames]

theorem read_slot (j : I d l i) (x : Slots (B l)) :
    tapeRead t (slots d l i (j,x)) = t j x := by simp [tapeRead]

theorem ink_slot (j : I d l i) (x : Slots (B l)) :
    ink (names z) (tapeRead t) (slots d l i (j,x)) = ink (block (z j)) (t j) x := by
  rw [ink,ink,read_slot,names_slot]
  rw [Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  ext c
  simp only [missingList,mem_filter,mem_univ,true_and]
  constructor
  · intro h y hy
    have := h (slots d l i (j,y)) (by simp only [names_slot,hy])
    rwa [read_slot] at this
  intro h y hy
  obtain ⟨⟨j',u⟩,rfl⟩ := (slots d l i).surjective y
  rw [names_slot,Prod.mk.injEq] at hy
  obtain ⟨rfl,e⟩ := hy
  rw [read_slot]
  exact h u e

theorem others_slot (j : I d l i) (x : Slots (B l)) (f : Slots (M d l i) → ℝ) :
    (∑ y ∈ others (names z) (slots d l i (j,x)), f y) =
      ∑ y ∈ others (block (z j)) x, f (slots d l i (j,y)) := by
  rw [others,sum_filter,← (slots d l i).sum_comp,Fintype.sum_prod_type,sum_eq_single j]
  · simp [names_slot,others,sum_filter]
  · intro a _ ne
    simp [names_slot,ne]
  simp

variable (rev : A → A) (v : ℕ → Mark A k → ℝ)

def rootValue (n : ℕ) (u : Z l × Tape l A k) :=
  ∑ y, v n (ink (block u.1) u.2 y)

def rowValue (s : Mark A k) (n : ℕ) (u : Z l × Tape l A k) :=
  ∑ y, chargeAt Prod.fst rev overlap (ink (block u.1) u.2) (others (block u.1)) v s n y

theorem root_sum (n : ℕ) :
    (∑ y, v n (ink (names z) (tapeRead t) y)) = ∑ j, rootValue v n (z j,t j) := by
  rw [← (slots d l i).sum_comp,Fintype.sum_prod_type]
  simp only [ink_slot,rootValue]

theorem row_sum (s : Mark A k) (n : ℕ) :
    (∑ y, chargeAt Prod.fst rev overlap (ink (names z) (tapeRead t))
      (others (names z)) v s n y) = ∑ j, rowValue rev v s n (z j,t j) := by
  rw [← (slots d l i).sum_comp,Fintype.sum_prod_type]
  simp only [rowValue,chargeAt,others_slot,ink_slot]

variable [Fintype A]

def matrixError (r : ℕ) := totalError Prod.fst rev overlap
  (ink (names z) (tapeRead t)) (others (names z)) v l r

theorem matrix_independent (hr : Function.Involutive rev) (start : ∀ s, v 0 s = 1) (r : ℕ) :
    independent (names z) (fun x => (tapeRead t x).incoming) (tapeTag t) rev r ≤
      ((∑ j, rootValue v r (z j,t j)) + matrixError z t rev v r) / M d l i := by
  have cap := capacity_of_sym (others (names z)) (fun x y => by
    simp only [others,mem_filter,mem_univ,true_and]
    exact and_congr eq_comm ne_comm) (star_degree (K:=fun _ => l) (d:=d) (i:=i) z)
  rw [← root_sum]
  exact div_le_div_of_nonneg_right
    (matrix_bound Prod.fst rev overlap (ink (names z) (tapeRead t)) (others (names z))
      v hr cap start r) (Nat.cast_nonneg _)

#print axioms matrix_independent
end Response.ERLower.Macro
