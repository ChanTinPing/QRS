module

public import Response.SATGraph.Processing
@[expose] public section

/-!
# Recoding an inventory of literal slots into the ordinary formula model

Sample one independent list of iid literals. Before applying the planted
permutation we may order this list *using the entire list*. Under a uniform
permutation the output is still exactly iid. To compare optima, by contrast,
we may rename the planted variables after seeing the list. The cost is only
the number of slots not aligned. No probability bound for an exact empirical
type is needed.
-/

open scoped Classical
open Finset Equiv Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

abbrev Ports (m : ℕ) := Fin m × Fin 3
abbrev Inventory (n m : ℕ) := Ports m → Lit n
abbrev OrderingOf (m : ℕ) := Perm (Ports m)

variable {n m : ℕ}

def assemble (v : Inventory n m) (e : OrderingOf m) : Formula n m :=
  fun i j => v (e (i,j))

def rename (v : Inventory n m) (d : Perm (Fin n)) : Inventory n m :=
  fun i => (d (v i).1,(v i).2)

def misses (a b : Inventory n m) := (univ.filter fun i => a i ≠ b i).card

theorem opt_edit (a b : Inventory n m) (e : OrderingOf m) :
    opt (assemble a e) ≤ opt (assemble b e) + misses a b := by
  obtain ⟨σ,hσ⟩ := exists_opt (assemble b e)
  rw [hσ]
  refine (opt_le _ σ).trans ?_
  let bad (v : Inventory n m) :=
    univ.filter fun i => ∀ j, σ (assemble v e i j).1 ≠ (assemble v e i j).2
  let D := univ.filter fun i => a i ≠ b i
  let owner (u : Ports m) := (e.symm u).1
  have hs : bad a ⊆ bad b ∪ D.image owner := by
    intro i hi
    by_cases hb : i ∈ bad b
    · exact mem_union_left _ hb
    apply mem_union_right
    simp only [bad,mem_filter,mem_univ,true_and] at hi hb
    push Not at hb
    obtain ⟨j,hj⟩ := hb
    refine mem_image.mpr ⟨e (i,j), mem_filter.mpr ⟨mem_univ _,?_⟩, by simp [owner]⟩
    intro h
    apply hi j
    change σ (a (e (i,j))).1 = (a (e (i,j))).2
    rw [h]
    exact hj
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem opt_rename (v : Inventory n m) (e : OrderingOf m) (d : Perm (Fin n)) :
    opt (assemble (rename v d) e) ≤ opt (assemble v e) := by
  obtain ⟨σ,hσ⟩ := exists_opt (assemble v e)
  rw [hσ]
  apply (opt_le _ (σ ∘ d.symm)).trans
  simp [violations,assemble,rename]
  exact le_rfl

theorem uniform_perm {X : Type} [Fintype X] [Nonempty X] (d : Perm X) (f : X → ℝ) :
    avg (uniform X) (fun x => f (d x)) = avg (uniform X) f :=
  Equiv.sum_comp d (fun x => (Fintype.card X:ℝ)⁻¹ * f x)

def slotsEquiv (n : ℕ) (e : OrderingOf m) : Inventory n m ≃ Formula n m where
  toFun v := assemble v e
  invFun F i := F (e.symm i).1 (e.symm i).2
  left_inv := by intro v; funext i; simp [assemble]
  right_inv := by intro F; funext i j; simp [assemble]

variable [NeZero n]

/-- An order can be chosen using all the independent entries, but not the
as yet unapplied permutation. -/
def decoder (order : Inventory n m → OrderingOf m) (e : OrderingOf m) :=
  push (uniform (Inventory n m)) (fun v => assemble (v ∘ order v) e)

theorem decode_uniform (order : Inventory n m → OrderingOf m) :
    mix (uniform _) (decoder order) = uniform (Formula n m) := by
  apply law_ext
  intro f
  simp only [avg_mix,decoder,avg_push]
  rw [Probe.swap]
  have hu (v : Inventory n m) :
      avg (uniform (OrderingOf m)) (fun e => f (assemble (v ∘ order v) e)) =
      avg (uniform (OrderingOf m)) (fun e => f (assemble v e)) := by
    let u : Perm (OrderingOf m) :=
      { toFun e := e.trans (order v)
        invFun e := e.trans (order v).symm
        left_inv := by intro e; apply Equiv.ext; intro x; simp
        right_inv := by intro e; apply Equiv.ext; intro x; simp }
    exact uniform_perm u (fun e => f (assemble v e))
  simp_rw [hu]
  rw [Probe.swap]
  have hb (e : OrderingOf m) :
      avg (uniform (Inventory n m)) (fun v => f (assemble v e)) =
      avg (uniform (Formula n m)) f := by
    unfold avg
    rw [← Equiv.sum_comp (slotsEquiv n e)]
    simp only [uniform,Fintype.card_congr (slotsEquiv n e)]
    rfl
  simp only [hb,avg_const]

theorem decode_cost (q : Probe.Law (OrderingOf m)) (order : Inventory n m → OrderingOf m) :
    flatCost (mix q (decoder order)) ≤ flatCost q :=
  flat_processing q _ (decode_uniform order)

theorem decode_loss (q : Probe.Law (OrderingOf m)) (v : Inventory n m)
    (order : Inventory n m → OrderingOf m) (names : Inventory n m → Perm (Fin n)) :
    avg (mix q (decoder order)) (fun F => (opt F : ℝ)) ≤
      avg q (fun e => (opt (assemble v e) : ℝ)) +
      avg (uniform (Inventory n m)) (fun t => (misses (t ∘ order t) (rename v (names t)) : ℝ)) := by
  let D := avg (uniform (Inventory n m))
    (fun t => (misses (t ∘ order t) (rename v (names t)) : ℝ))
  rw [avg_mix]
  refine (Probe.mono q (g := fun e => (opt (assemble v e):ℝ) + D) ?_).trans_eq ?_
  · intro e
    rw [decoder,avg_push]
    have b (t : Inventory n m) : opt (assemble (t ∘ order t) e) ≤
        opt (assemble v e) + misses (t ∘ order t) (rename v (names t)) :=
      (opt_edit _ _ e).trans (Nat.add_le_add_right (opt_rename v e (names t)) _)
    have c := Probe.mono (uniform (Inventory n m))
      (f := fun t => (opt (assemble (t ∘ order t) e):ℝ))
      (g := fun t => (opt (assemble v e):ℝ) + (misses (t ∘ order t) (rename v (names t)):ℝ))
      (fun t => by exact_mod_cast b t)
    rwa [Probe.add,avg_const] at c
  rw [Probe.add,avg_const]

end Response.SATGraph
