module

public import Response.Regular.TwinLimits
public import Response.Regular.TwinPairs
public import Response.Regular.SplitPairs
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

abbrev Msg (V : Type) (k n : ℕ) := V × Fin (n+1) → Option (Fin k)
abbrev Graph (V : Type) (n : ℕ) := Net (V × Fin (n+1)) V

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n j : ℕ} {p η δ ρ : ℝ} {g : FixedInput (Fin k) n p}

def hard (G : Graph V n) (m : Msg V k n) := centreTape (inTape G m)

def matrix (G : Graph V n) (a : Msg V k n × Msg V k n) :=
  hardOverlap k (hard G a.1) (hard G a.2)

def low (G : Graph V n) (u : Finset (Msg V k n)) (δ : ℝ) :=
  (u ×ˢ u).filter fun a => ∀ i j, matrix G a i j ≤ 5*δ

def middle (G : Graph V n) (u : Finset (Msg V k n)) (δ : ℝ) :=
  (u ×ˢ u).filter fun a => MiddleCase (5*δ) (matrix G a)

def near (G : Graph V n) (u : Finset (Msg V k n)) (δ : ℝ) :=
  (u ×ˢ u).filter fun a => RowNear δ (matrix G a)

omit [DecidableEq V] in
theorem split (G : Graph V n) (u : Finset (Msg V k n)) (δ : ℝ) :
    (u.card:ℝ)^2 ≤ (low G u δ).card + ((near G u δ).card:ℝ) + (middle G u δ).card := by
  have sub : u ×ˢ u ⊆ (low G u δ ∪ near G u δ) ∪ middle G u δ := by
    intro a ha
    by_cases h : ∀ i j, matrix G a i j ≤ 5*δ
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    push Not at h
    obtain ⟨i,j,h⟩ := h
    by_cases m : RowNear δ (matrix G a)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,m⟩))
    unfold RowNear at m
    push Not at m
    exact mem_union_right _ (mem_filter.mpr ⟨ha,⟨i,j,h.le⟩,m⟩)
  have e := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_product,← sq] at e
  exact_mod_cast e

def Cut (P : StarProfile V E g η) (G : Graph V n) (u : Finset (Msg V k n))
    (j : ℕ) (δ ρ : ℝ) : Prop :=
  u = ∅ ∨ ∃ (bad : Finset (V × Fin (n+1))) (l b r : ℕ) (t : ℝ)
    (blocks : Msg V k n → V → V),
    0 < l ∧ 0 < b ∧ 0 < t ∧ G.locallySparse bad l ∧
    ((bad.card + Fintype.card (V × Fin (n+1)) / l:ℕ):ℝ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ) ∧
    ((bad.card + Fintype.card (V × Fin (n+1)) / l:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    ((2*r:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    exp η-1 + ((k:ℝ)/Fintype.card V)*(2*t) ≤ min δ (1/((j:ℝ)+1)) ∧
    (∀ m ∈ u, G.Eligible (T:=Fin k) t (blocks m) 0 b m) ∧
    (∀ m ∈ u, inTape G m ∈ typeSet V P.t) ∧
    (∀ m ∈ u, NoLargeChanges G m (hard G m) k δ r)

omit [DecidableEq V] in
theorem valid {G : Graph V n} (src : G.src = Prod.fst)
    {t : ℝ} {B : V → V} {b : ℕ} {m : Msg V k n}
    (h : G.Eligible (T:=Fin k) t B 0 b m) : G.Valid m (hard G m) := by
  obtain ⟨a,_,ok,_⟩ := h.valid
  rw [hard,← ((valid_tape G src m a).mp ok).2.2]
  exact ok

end Response.Regular.Twin
