module

public import Response.Regular.UniformNear
public import Response.Regular.TwinNear
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

theorem hardOverlap_swap {V C : Type} [Fintype V] [DecidableEq C] (k : ℝ)
    (a b : V → Option C) (i j : C) :
    hardOverlap k a b i j = hardOverlap k b a j i := by
  simp only [hardOverlap, measuredOverlap, hist_sum, jointMap, Prod.mk.injEq, and_comm]

theorem rowNear_flip {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]
    {k δ : ℝ} (hk : 0 ≤ k) (hd : δ ≤ 0.001) {a b : V → Option C}
    (cap : upperHard k δ b) (h : RowNear δ (hardOverlap k a b)) :
    RowNear δ (hardOverlap k b a) := by
  obtain ⟨σ,hσ⟩ := hard_permutation hk hd cap h
  intro j
  refine ⟨σ.symm j, ?_⟩
  rw [hardOverlap_swap]
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm j)

private theorem card_of_orient {A : Type} [DecidableEq A] (s t : Finset (A × A))
    (h : ∀ p ∈ s, p ∈ t ∨ p.swap ∈ t) : s.card ≤ t.card + t.card := by
  have sub : s ⊆ t ∪ t.image Prod.swap := by
    intro p hp
    rcases h p hp with ht|ht
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_image.mpr ⟨p.swap,ht,Prod.swap_swap p⟩)
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- Each pair is charged to its endpoint with more hard vertices.
The two directions cost a single factor of two, uniformly in the number of types. -/
theorem uniform_near_mixed (C : Type) [Fintype C] [DecidableEq C] {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] (G : Net S V)
      {bad : Finset S} {g r : ℕ} {δ : ℝ}, Fintype.card V = N →
      0 < g → G.locallySparse bad g → δ ≤ 0.001 →
      ((2*r:ℕ):ℝ) ≤ ρ*N → ((bad.card+Fintype.card S/g:ℕ):ℝ) ≤ ρ*N →
      ∀ (u : Finset (S → Option C)) (s : Finset ((S → Option C) × (S → Option C)))
        (H : (S → Option C) → V → Option C),
        (∀ m ∈ u, G.Valid m (H m)) →
        (∀ m ∈ u, upperHard (Fintype.card C) δ (H m)) →
        (∀ m ∈ u, NoLargeChanges G m (H m) (Fintype.card C) δ r) →
        (∀ p ∈ s, p.1 ∈ u ∧ p.2 ∈ u) →
        (∀ p ∈ s, RowNear δ (hardOverlap (Fintype.card C) (H p.1) (H p.2))) →
        (s.card:ℝ) ≤ u.card * exp (ε*N) := by
  obtain ⟨ρ,hp,good⟩ := uniform_near C (half_pos he)
  refine ⟨ρ,hp,?_⟩
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (half_pos he)
  filter_upwards [good,z.eventually (eventually_ge_atTop (log 2))] with N w pay
  intro V S _ _ _ G bad g r δ card hg hs hd hm hb u s H valid mass expan sub near
  let t := (u ×ˢ u).filter fun p =>
    (hardVertices (H p.2)).card ≤ (hardVertices (H p.1)).card ∧
    RowNear δ (hardOverlap (Fintype.card C) (H p.1) (H p.2))
  have cov : s.card ≤ t.card + t.card := by
    apply card_of_orient
    intro p hp
    obtain ⟨a,b⟩ := sub p hp
    rcases le_total (hardVertices (H p.2)).card (hardVertices (H p.1)).card with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,h,near p hp⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,h,
        rowNear_flip (Nat.cast_nonneg _) hd (mass p.2 b) (near p hp)⟩)
  have ht := w G (r:=r) (a:=0) card hg hs hd (by simpa only [add_zero] using hm) hb
    u t H valid mass expan (fun _ h => mem_product.mp (mem_filter.mp h).1)
    (fun _ h => by rw [add_zero]; exact (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2)
  have h2 : (2:ℝ) ≤ exp (ε/2 * N) := (Real.log_le_iff_le_exp (by norm_num)).mp pay
  calc
    (s.card:ℝ) ≤ (t.card:ℝ) + t.card := by exact_mod_cast cov
    _ ≤ u.card * exp (ε/2*N) + u.card * exp (ε/2*N) := add_le_add ht ht
    _ = (u.card:ℝ) * (2 * exp (ε/2*N)) := by ring
    _ ≤ (u.card:ℝ) * (exp (ε/2*N) * exp (ε/2*N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (Nat.cast_nonneg _)
    _ = _ := by rw [← exp_add, show ε/2*N + ε/2*N = ε*N by ring]

namespace Twin

variable {V : Type} [Fintype V] {k n : ℕ}

/-- Only the measured frequencies enter the pair bounds. No parity restriction is
imposed on the underlying star counts. -/
def FrequencyBounds (G : Graph V n) (j : ℕ) (δ t : ℝ) (m : Msg V k n) : Prop :=
  upperHard k δ (hard G m) ∧ hardFrequency k δ (hard G m) ∧
  ∀ a ∈ colours G colourTest (2*t) m, closeFrequency k j δ a

/-- All messages use a common pruning scale but can have different star profiles. -/
def MixedCut
    (G : Graph V n) (u : Finset (Msg V k n)) (j : ℕ) (δ ρ : ℝ) : Prop :=
  u = ∅ ∨ ∃ (bad : Finset (V × Fin (n+1))) (l b r : ℕ) (t : ℝ)
    (blocks : Msg V k n → V → V),
    0 < l ∧ 0 < b ∧ 0 < t ∧ G.locallySparse bad l ∧
    ((bad.card + Fintype.card (V × Fin (n+1)) / l:ℕ):ℝ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ) ∧
    ((bad.card + Fintype.card (V × Fin (n+1)) / l:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    ((2*r:ℕ):ℝ) ≤ ρ*Fintype.card V ∧
    (∀ m ∈ u, G.Eligible (T:=Fin k) t (blocks m) 0 b m) ∧
    (∀ m ∈ u, FrequencyBounds G j δ t m) ∧
    (∀ m ∈ u, NoLargeChanges G m (hard G m) k δ r)

theorem near_bound_mixed (k : ℕ) {ε δ : ℝ} (he : 0 < ε) (hd : δ ≤ 0.001) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
        (G : Graph V n) (u : Finset (Msg V k n)) (j : ℕ),
        G.src = Prod.fst → Fintype.card V = N →
        MixedCut G u j δ ρ → ((near G u δ).card:ℝ) ≤ u.card * exp (ε*N) := by
  obtain ⟨ρ,hp,good⟩ := uniform_near_mixed (Fin k) he
  refine ⟨ρ,hp,?_⟩
  filter_upwards [good] with N w
  intro V _ _ n G u j src card h
  subst N
  rcases h with z|⟨bad,l,b,r,t,B,hl,_,_,sparse,_,bit,rad,ok,typ,gap⟩
  · simp [near,z]
  have su (q) (hq : q ∈ near G u δ) := mem_product.mp (mem_filter.mp hq).1
  refine w G (r:=r) rfl hl sparse hd rad bit u _ (hard G)
    (fun m mh => valid src (ok m mh)) ?_ ?_ su ?_
  · rw [Fintype.card_fin]
    exact fun m hm => (typ m hm).1
  · simpa only [Fintype.card_fin] using gap
  · intro q hq
    rw [Fintype.card_fin]
    exact (mem_filter.mp hq).2

end Twin
end Response.Regular
