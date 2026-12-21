module

public import RegularPlantedLimit
public import RegularPairCoordinates
public import Response.Regular.PivotTypes
public import Response.Regular.MeshWindow
@[expose] public section

/-! Central type weights live on all words, with zero weight on tapes
using letters outside the feasible alphabet. -/
open Finset Filter Equiv Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {X W A B E : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] [DecidableEq A] [Fintype A] {n d : ℕ}

def windowTilt (d n : ℕ) (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ) (t : W → ℕ) : ℝ :=
  if (∀ w, w ∉ Set.range b → t w = 0) ∧ (t ∘ b) ∈ s then
    (Fintype.card (Config d n) : ℝ)⁻¹ / Z else 0

omit [DecidableEq X] in
theorem windowTilt_support (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ) (t : W → ℕ)
    (ht : windowTilt d n b s Z t ≠ 0) :
    (∀ w, w ∉ Set.range b → t w = 0) ∧ (t ∘ b) ∈ s := by
  by_contra h
  exact ht (ite_eq_right h)

omit [DecidableEq X] in
theorem windowTilt_nonneg (b : X ↪ W) (s : Finset (X → ℕ)) {Z : ℝ} (hZ : 0 ≤ Z) (t : W → ℕ) :
    0 ≤ windowTilt d n b s Z t := by
  unfold windowTilt
  split <;> positivity

theorem windowTilt_image (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ) (x : Fin n → X) :
    windowTilt d n b s Z (histogram (b ∘ x)) =
      if histogram x ∈ s then (Fintype.card (Config d n) : ℝ)⁻¹ / Z else 0 := by
  have full : ∀ w, w ∉ Set.range b → histogram (b ∘ x) w = 0 := by
    intro w hw
    rw [hist_sum]
    exact sum_eq_zero fun i _ => ite_eq_right fun e => hw ⟨x i,e⟩
  have h : histogram (b ∘ x) ∘ b = histogram x := by
    ext z
    simp only [Function.comp_apply,hist_sum,b.injective.eq_iff]
  rw [windowTilt,h]
  exact if_congr (and_iff_right full) rfl rfl

omit [DecidableEq X] in
theorem windowTilt_preimage (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ) (y : Fin n → W)
    (h : windowTilt d n b s Z (histogram y) ≠ 0) :
    ∃ x : Fin n → X, b ∘ x = y := by
  have all (i) : y i ∈ Set.range b := by
    by_contra e
    have z := (windowTilt_support _ _ _ _ h).1 _ e
    rw [hist_sum] at z
    have u := single_le_sum (f:=fun j => if y j = y i then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [z] at u
  choose x hx using all
  exact ⟨x,funext hx⟩

omit [Fintype E] [DecidableEq E] [Fintype A] [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] [DecidableEq A] in
theorem aligned_fit (φ : E × Bool ≃ socket n d) (τ : socket n d → socket n d)
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b))
    (rev : A → A) (inv : Function.Involutive rev) (r : B → B) (emb : A ↪ B)
    (hr : ∀ a, r (emb a) = emb (rev a)) (lab : E × Bool → A)
    (c : socket n d → B) (hc : ∀ i, c (φ i) = emb (lab i)) (σ : Perm (E × Bool)) :
    aligned τ r c (φ.permCongr σ) ↔ lab ∘ σ = dup rev (fun i => lab (σ (i,false))) := by
  have step (i : E × Bool) :
      mate τ (φ.permCongr σ) (φ (σ i)) = φ (σ (i.1,!i.2)) := by
    have e : (φ.permCongr σ).symm = φ.permCongr σ.symm := rfl
    simp only [mate,e,permCongr_apply,symm_apply_apply,hτ]
  constructor
  · intro h
    funext ⟨a,b⟩
    cases b
    · rfl
    have u := h (φ (σ (a,false)))
    rw [step,hc,hc,hr] at u
    exact emb.injective u
  · intro h j
    obtain ⟨i,rfl⟩ := φ.surjective j
    obtain ⟨⟨a,b⟩,rfl⟩ := σ.surjective i
    rw [step,hc,hc,hr]
    have u : lab (σ (a,true)) = rev (lab (σ (a,false))) := congrFun h (a,true)
    cases b
    · exact congrArg emb u
    · exact congrArg emb ((inv _).symm.trans (congrArg rev u.symm))

end Response.Regular.PairingLimit.Planted
