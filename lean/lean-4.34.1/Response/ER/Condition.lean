module

public import Response.ER.Array
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe
variable {X C J : Type} [Fintype X] (μ : Law X)

theorem union_bound (m : ℕ) (T : Finset C) (F : Family X C) (G : C → Family X C)
    (h : ∀ σ ∈ F, ∃ i ∈ T, σ ∈ G i) :
    survives μ m F ≤ ∑ i ∈ T, survives μ m (G i) := by
  induction m generalizing F G with
  | zero =>
    by_cases he : F.Nonempty
    · obtain ⟨σ,hσ⟩ := he
      obtain ⟨i,hi,hi'⟩ := h σ hσ
      apply le_trans _ (single_le_sum (f := fun j => survives μ 0 (G j))
        (fun _ _ => (mem μ _ _).1) hi)
      simp [survives,show F.Nonempty from ⟨σ,hσ⟩,show (G i).Nonempty from ⟨σ,hi'⟩]
    · have h0 : survives μ 0 F = 0 := by simp [survives,he]
      rw [h0]
      exact sum_nonneg fun _ _ => (mem μ _ _).1
  | succ n ih =>
    simp only [survives,← avg_sum]
    apply mono
    intro x
    apply mono
    intro y
    apply ih
    rintro σ ⟨h1,h2⟩
    obtain ⟨i,hi,hi'⟩ := h σ h1
    exact ⟨i,hi,hi',h2⟩

variable [DecidableEq C]
def Forces (T : Finset C) (F : Family X C) (g : (J → X) → ℝ) :=
  ∀ x, g x ≠ 0 → ∀ σ ∈ F, ∀ i ∈ T, ∃ u, σ (x u) = some i

theorem branch (m : ℕ) (F : Family X C) (T : Finset C) (hT : T.Nonempty) (x : X) :
    ∃ z ∈ T, ∃ G : Family X C, survives μ m F ≤ T.card * survives μ m G ∧
      ∀ σ ∈ G, σ ∈ F ∧ ∀ i ∈ T.erase z, σ x ≠ some i := by
  let G (z : C) : Family X C := {σ | σ ∈ F ∧ ∀ i ∈ T.erase z, σ x ≠ some i}
  have h : ∀ σ ∈ F, ∃ i ∈ T, σ ∈ G i := by
    intro σ hσ
    by_cases he : ∃ z ∈ T, σ x = some z
    · obtain ⟨z,hz,hz'⟩ := he
      refine ⟨z,hz,hσ,?_⟩
      intro i hi hix
      exact (mem_erase.mp hi).1 (Option.some.inj (hix.symm.trans hz'))
    · obtain ⟨z,hz⟩ := hT
      exact ⟨z,hz,hσ,fun i hi hx => he ⟨i,(mem_erase.mp hi).2,hx⟩⟩
  obtain ⟨z,hz,hmax⟩ := T.exists_max_image (fun i => survives μ m (G i)) hT
  refine ⟨z,hz,G z,(union_bound μ m T F G h).trans ?_,fun _ ha => ha⟩
  simpa using sum_le_sum hmax

variable [Fintype J] [DecidableEq J]

def Mass (μ : Law X) (J C : Type) [Fintype J] [DecidableEq J] (t r : ℕ) (S A : ℝ) :=
  ∀ (T : Finset C) (F : Family X C) (g : (J → X) → ℝ), T.card = r →
    S ≤ survives μ t F → (∀ x, g x ∈ Set.Icc (0:ℝ) 1) → Forces T F g → avg (iid μ J) g ≤ A

theorem condition {t r : ℕ} {S A : ℝ} (h : Mass μ J C t r S A) (s : Finset J)
    (T : Finset C) (F : Family X C) (g : (J → X) → ℝ)
    (hc : T.card = r+s.card) (ht : T.card ≤ 3) (_hs : 0 ≤ S)
    (he : 3^s.card*S ≤ survives μ t F) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (hf : Forces T F g) (x : J → X) :
    avg (iid μ J) (fun y => g (splice sᶜ x y)) ≤ A := by
  induction s using Finset.induction_on generalizing T F g with
  | empty =>
    have h₁ (y : J → X) : splice (∅ : Finset J)ᶜ x y = y := by ext; simp [splice]
    simp only [h₁]
    exact h T F g (by simpa using hc) (by simpa using he) hg hf
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv] at hc he
    obtain ⟨z,hz,G,hG,hsub⟩ := branch μ t F T (card_pos.mp (by omega)) (x v)
    have hn := (mem μ t G).1
    have hh : 3^s.card*S ≤ survives μ t G := by
      have hc' : (T.card:ℝ) ≤ 3 := by exact_mod_cast ht
      rw [pow_succ] at he
      nlinarith
    let f := fun y => g (Function.update y v (x v))
    have hr : Forces (T.erase z) G f := by
      intro y hy σ hσ i hi
      obtain ⟨a,ha⟩ := hf _ hy σ (hsub σ hσ).1 i (mem_erase.mp hi).2
      have hv' : a ≠ v := by
        rintro rfl
        exact (hsub σ hσ).2 i hi (by simpa using ha)
      exact ⟨a,by rwa [Function.update_of_ne hv'] at ha⟩
    have h₁ (y : J → X) : splice (insert v s)ᶜ x y =
        Function.update (splice sᶜ x y) v (x v) := by
      funext a
      by_cases ha : a = v
      · subst a; simp [splice]
      · simp [splice,ha]
    simp_rw [h₁]
    exact ih (T.erase z) G f (by rw [card_erase_of_mem hz]; omega)
      (by rw [card_erase_of_mem hz]; omega) hh (fun _ => hg _) hr
end Response.ER.Probe
