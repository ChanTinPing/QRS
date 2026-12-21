module

public import Response.SATGraph.Completion
public import Response.SATGraph.Strict
@[expose] public section

/-!
# The observable partial graph suffices

The objective below tests only clauses all three of whose variables have
already been supplied. Every completion can cost at most one more violated
clause for each open left slot. No local property of a random completion is
needed in the final transfer.
-/

open scoped Classical Topology
open Filter Finset Real Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

variable {n m h : ℕ}

def visible (v : Inventory n m) (P : OpenGraph (Ports m) h) (σ : Assignment n) :=
  (univ.filter fun i : Fin m => ∀ j : Fin 3, ∃ hj : (i,j) ∉ P.1.val,
    let l := v (P.2 ⟨(i,j),hj⟩); σ l.1 ≠ l.2).card

def openOpt (v : Inventory n m) (P : OpenGraph (Ports m) h) :=
  univ.inf' univ_nonempty (visible v P)

theorem openOpt_le (v : Inventory n m) (P : OpenGraph (Ports m) h) (σ : Assignment n) :
    openOpt v P ≤ visible v P σ := inf'_le _ (mem_univ _)

theorem fill_loss (v : Inventory n m) (P : OpenGraph (Ports m) h) (e : Completions P) :
    opt (assemble v e.val) ≤ openOpt v P + h := by
  obtain ⟨σ,_,hs⟩ := exists_mem_eq_inf' univ_nonempty (visible v P)
  rw [openOpt,hs]
  refine (opt_le _ σ).trans ?_
  let A := univ.filter fun i => ∀ j, σ (assemble v e.val i j).1 ≠ (assemble v e.val i j).2
  let B := univ.filter fun i : Fin m => ∀ j : Fin 3, ∃ hj : (i,j) ∉ P.1.val,
    let l := v (P.2 ⟨(i,j),hj⟩); σ l.1 ≠ l.2
  have ht : A ⊆ B ∪ P.1.val.image Prod.fst := by
    intro i hi
    by_cases bad : ∃ j, (i,j) ∈ P.1.val
    · obtain ⟨j,hj⟩ := bad
      exact mem_union_right _ (mem_image.mpr ⟨(i,j),hj,rfl⟩)
    push Not at bad
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,fun j => ⟨bad j,?_⟩⟩
    dsimp only
    rw [← restrict_eq P e]
    exact (mem_filter.mp hi).2 j
  have hb : (P.1.val.image Prod.fst).card ≤ h :=
    card_image_le.trans_eq P.1.property
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

theorem complete_opt (v : Inventory n m) (q : Probe.Law (OpenGraph (Ports m) h)) :
    avg (mix q completion) (fun e => (opt (assemble v e):ℝ)) ≤
      avg q (fun P => (openOpt v P:ℝ)) + h := by
  rw [avg_mix]
  refine (Probe.mono q (g := fun P => (openOpt v P:ℝ) + h) ?_).trans_eq ?_
  · intro P
    rw [completion,avg_push]
    exact (Probe.mono (uniform (Completions P))
      (g := fun _ => (openOpt v P:ℝ) + h)
      (fun e => by exact_mod_cast fill_loss v P e)).trans_eq (avg_const _ _)
  rw [Probe.add,avg_const]

theorem law_nonempty {X : Type} [Fintype X] (q : Probe.Law X) : Nonempty X := by
  by_contra! h
  have t := q.total
  simp at t

structure OpenPlanting (b Ψ : ℝ) where
  N : ℕ → ℕ
  M : ℕ → ℕ
  H : ℕ → ℕ
  positive : ∀ i, 0 < N i
  v : ∀ i, Inventory (N i) (M i)
  q : ∀ i, Probe.Law (OpenGraph (Ports (M i)) (H i))
  rate : ℕ → ℝ
  growing : Tendsto N atTop atTop
  density : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 b)
  holes : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 0)
  types : Conforms v b
  soft : Tendsto (fun i => avg (q i) (fun P => (openOpt (v i) P:ℝ))/N i) atTop (𝓝 0)
  entropy : ∀ᶠ i in atTop, flatCost (q i)/N i ≤ rate i
  price : Tendsto rate atTop (𝓝 Ψ)

variable {b Ψ : ℝ}

def OpenPlanting.fill (W : OpenPlanting b Ψ) : PermPlanting b Ψ := by
  refine ⟨W.N,W.M,W.positive,W.v,(fun i => mix (W.q i) completion),W.rate,
    W.growing,W.density,W.types,?_,?_,W.price⟩
  · have ht := W.soft.add W.holes
    rw [add_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · exact fun _ => div_nonneg (Probe.nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    intro i
    have he := div_le_div_of_nonneg_right (complete_opt (W.v i) (W.q i))
      (Nat.cast_nonneg (α := ℝ) (W.N i))
    rw [add_div] at he
    exact he
  · filter_upwards [W.entropy] with i hi
    let : Nonempty (OpenGraph (Ports (W.M i)) (W.H i)) := law_nonempty (W.q i)
    exact (div_le_div_of_nonneg_right (complete_cost (W.q i)) (Nat.cast_nonneg _)).trans hi

theorem OpenPlanting.graph_bound (W : OpenPlanting b Ψ) (hb : 0 < b) :
    minDensity b ≤ √(b * Ψ / 2) := W.fill.graph_bound hb

theorem OpenPlanting.strict {a : ℝ} (W : OpenPlanting b 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 8)
    {m : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) (u : Bool) :
    Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1) :=
  W.fill.strict ha hab hb hm u

end Response.SATGraph
