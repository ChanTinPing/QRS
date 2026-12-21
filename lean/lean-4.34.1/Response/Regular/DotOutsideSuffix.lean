module

public import Response.Regular.DotOutsideRotation
@[expose] public section

/-! Reindexing uniform permutations to read an ordered pair of slots, while
preserving every already-seen physical socket. -/

open Equiv Finset
namespace Response.Regular.DotOuter

theorem exists_suffix_pair_map {N used : ℕ} (u v i j : Fin N)
    (hu : used ≤ (u:ℕ)) (hv : used ≤ (v:ℕ))
    (hi : used ≤ (i:ℕ)) (hj : used ≤ (j:ℕ)) (huv : u ≠ v) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin N), π u = i ∧ π v = j ∧
      ∀ s : Fin N, (s:ℕ)<used → π s = s := by
  let e := Equiv.swap u i
  let w := e.symm j
  have wu : w ≠ u := by
    intro he
    have rwj : e w = j := e.apply_symm_apply _
    rw [he] at rwj
    exact hij ((Equiv.swap_apply_left u i).symm.trans rwj)
  have fix {s : Fin N} (hs : (s:ℕ)<used) : e s = s := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro eq; have z := congrArg Fin.val eq; omega
    · intro eq; have z := congrArg Fin.val eq; omega
  refine ⟨(Equiv.swap v w).trans e,?_,?_,?_⟩
  · change e (Equiv.swap v w u) = i
    rw [Equiv.swap_apply_of_ne_of_ne huv (Ne.symm wu)]
    exact Equiv.swap_apply_left _ _
  · change e (Equiv.swap v w v) = j
    rw [Equiv.swap_apply_left]
    exact e.apply_symm_apply _
  · intro s hs
    change e (Equiv.swap v w s) = s
    have hsw : s ≠ w := by
      intro eq
      have q : e s = j := by rw [eq]; exact e.apply_symm_apply j
      rw [fix hs] at q
      have z := congrArg Fin.val q
      omega
    have hsv : s ≠ v := by intro eq; have z := congrArg Fin.val eq; omega
    rw [Equiv.swap_apply_of_ne_of_ne hsv hsw,fix hs]

def prefixFn {N : ℕ} (used : ℕ) (σ : Equiv.Perm (Fin N)) :=
  fun i : {i : Fin N // (i:ℕ)<used} => σ i.val

theorem uniform_suffix_pair {N used : ℕ} {A : Type} [AddCommMonoid A]
    (f : ({i : Fin N // (i:ℕ)<used} → Fin N) → Fin N → Fin N → A)
    (u v i j : Fin N)
    (hu : used ≤ (u:ℕ)) (hv : used ≤ (v:ℕ))
    (hi : used ≤ (i:ℕ)) (hj : used ≤ (j:ℕ)) (huv : u ≠ v) (hij : i ≠ j) :
    (∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ u) (σ v)) =
      ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ i) (σ j) := by
  obtain ⟨π, pu, pv, pf⟩ := exists_suffix_pair_map u v i j hu hv hi hj huv hij
  have h := perm_sum_comp π (fun σ => f (prefixFn used σ) (σ u) (σ v))
  rw [← h]
  refine sum_congr rfl fun σ _ => ?_
  have same : prefixFn used (π.trans σ) = prefixFn used σ := by
    funext x
    change σ (π x.val) = σ x.val
    rw [pf _ x.property]
  rw [same]
  change f (prefixFn used σ) (σ (π u)) (σ (π v)) =
    f (prefixFn used σ) (σ i) (σ j)
  rw [pu,pv]

#print axioms uniform_suffix_pair
end Response.Regular.DotOuter
