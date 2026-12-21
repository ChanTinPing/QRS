module

public import BookJointSurvivalAssembly
@[expose] public section

/-! Labeled embeddings pay the stopped spread exactly once for each
distinct resource: r prescribed roots, j extras, and two per ordinary
birth. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.CodegreeMomentAssembly
open scoped BigOperators

def birthResources {m : ℕ} (label : Fin m → ℕ) (parent : Fin m → Bool → ℕ) : Finset Edge :=
  Finset.univ.image fun ib : Fin m × Bool => edge (label ib.1) (parent ib.1 ib.2)

theorem birthResources_card {m : ℕ} (label : Fin m → ℕ) (parent : Fin m → Bool → ℕ)
    (rank : ℕ → ℕ) (hLabel : Function.Injective label)
    (hTwo : ∀ i, Function.Injective (parent i))
    (hOlder : ∀ i j, rank (parent i j) < rank (label i)) :
    (birthResources label parent).card = 2*m := by
  unfold birthResources
  rw [Finset.card_image_of_injective]
  · simp [mul_comm]
  · rintro ⟨i,b⟩ ⟨j,c⟩ hEdge
    change edge (label i) (parent i b) = edge (label j) (parent j c) at hEdge
    rcases edge_eq_iff.mp hEdge with h | h
    · have he := hLabel h.1
      subst j
      have he' := hTwo i h.2
      subst c
      rfl
    · have hR := hOlder i b
      rw [h.2, h.1] at hR
      exact ((not_lt_of_ge (hOlder j c).le) hR).elim

theorem birthResources_disjoint_seed {m : ℕ}
    (seed : Finset Edge) (label : Fin m → ℕ) (parent : Fin m → Bool → ℕ) (rank : ℕ → ℕ)
    (hSeed : ∀ e ∈ seed, rank e.1 = 0 ∧ rank e.2 = 0)
    (hNew : ∀ i, 0 < rank (label i)) :
    Disjoint seed (birthResources label parent) := by
  apply Finset.disjoint_left.mpr
  intro e he hB
  obtain ⟨⟨i,j⟩,_,hEq⟩ := Finset.mem_image.mp hB
  change edge (label i) (parent i j) = e at hEq
  have hS := hSeed _ he
  rw [← hEq] at hS
  have hL := hNew i
  rcases le_total (label i) (parent i j) with hl | hl
  · rw [edge_of_le hl] at hS
    exact (Nat.ne_of_gt hL) hS.1
  · rw [edge_comm (label i),edge_of_le hl] at hS
    exact (Nat.ne_of_gt hL) hS.2

theorem scaffold_card {m : ℕ} (seed extra : Finset Edge)
    (label : Fin m → ℕ) (parent : Fin m → Bool → ℕ) (rank : ℕ → ℕ)
    (hSeed : ∀ e ∈ seed, rank e.1 = 0 ∧ rank e.2 = 0)
    (hNew : ∀ i, 0 < rank (label i)) (hLabel : Function.Injective label)
    (hTwo : ∀ i, Function.Injective (parent i))
    (hOlder : ∀ i j, rank (parent i j) < rank (label i))
    (hExtra : Disjoint (seed ∪ birthResources label parent) extra) :
    (seed ∪ birthResources label parent ∪ extra).card = seed.card+extra.card+2*m := by
  rw [Finset.card_union_of_disjoint hExtra,
    Finset.card_union_of_disjoint (birthResources_disjoint_seed seed label parent rank hSeed hNew),
    birthResources_card label parent rank hLabel hTwo hOlder]
  omega

/-- Count labels, not embeddings with repetition: all valid completions
are a subset of the n^m label vectors. Each stopped prefix land costs
the same power dictated by the exact resource count. -/
theorem labelled_scaffold_spread_bound {W : Type*} (D : OutcomeLaw W)
    {m n r j : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (good : W → Bool) (g : W → Graph)
    (embs : Finset (Fin m → Fin n)) (edges : (Fin m → Fin n) → Finset Edge)
    (hEdges : ∀ v ∈ embs, (edges v).card = r+j+2*m)
    (spread : ∀ v ∈ embs, prob D (seedHit good g (edges v)) ≤ p^((edges v).card))
    (P : W → Bool)
    (hP : ∀ w ∈ D.outcomes, P w = true → ∃ v ∈ embs, seedHit good g (edges v) w = true) :
    prob D P ≤ p^(r+j) * ((n : ℝ)*p^2)^m := by
  classical
  have hN : embs.card ≤ n^m := by
    have hF := Finset.card_le_univ embs
    rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hF
  calc
    _ ≤ ∑ v ∈ embs, prob D (seedHit good g (edges v)) :=
      prob_cover D embs P (fun v => seedHit good g (edges v)) hP
    _ ≤ ∑ _v ∈ embs, p^(r+j+2*m) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← hEdges v hv]
      exact spread v hv
    _ = (embs.card : ℝ)*p^(r+j+2*m) := by simp
    _ ≤ (n : ℝ)^m*p^(r+j+2*m) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hN) (pow_nonneg hp _)
    _ = _ := by rw [pow_add p (r+j),pow_mul p 2 m,mul_pow]; ring

end JSP960.BookJointSurvival

