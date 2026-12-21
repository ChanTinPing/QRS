module

public import Response.Regular.FixedRecord
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω W I A : Type} [DecidableEq W] [DecidableEq A] [Fintype W]

def SwitchInvariant (t : Finset Ω) (μ : Ω → ℝ) (r : Ω → W → W) (c : W → A) :=
  ∀ a b, c a = c b → ∀ P : (W → W) → Prop,
    eventWeight t μ (fun ω => P (r ω)) =
      eventWeight t μ (fun ω => P (Equiv.swap a b ∘ r ω ∘ Equiv.swap a b))

def assigned (x y : I → W) (s : Finset I) (r : W → W) :=
  ∀ i ∈ s, r (x i) = y i

def remaining (c : W → A) (y : I → W) (s : Finset I) (i : I) :=
  (univ.filter fun z => c z = c (y i)) \ s.image y

theorem exchange_step {t : Finset Ω} {μ : Ω → ℝ} {r : Ω → W → W} {c : W → A}
    (inv : SwitchInvariant t μ r c) {x y : I → W} (inj : Function.Injective y)
    (split : ∀ i j, c (x i) ≠ c (y j)) {s : Finset I} {i : I} (hi : i ∉ s)
    {w : W} (hw : w ∈ remaining c y s i) :
    eventWeight t μ (fun ω => assigned x y s (r ω) ∧ r ω (x i) = y i) =
    eventWeight t μ (fun ω => assigned x y s (r ω) ∧ r ω (x i) = w) := by
  obtain ⟨eq,unused⟩ := mem_sdiff.mp hw
  have ec := (mem_filter.mp eq).2
  let σ := Equiv.swap w (y i)
  have sx (j) : σ (x j) = x j := Equiv.swap_apply_of_ne_of_ne
    (fun h => split j i ((congrArg c h).trans ec)) (fun h => split j i (congrArg c h))
  have sy (j) (hj : j ∈ s) : σ (y j) = y j := Equiv.swap_apply_of_ne_of_ne
    (fun h => unused (mem_image.mpr ⟨j,hj,h⟩)) (fun h => hi (inj h ▸ hj))
  rw [inv _ _ ec (fun q => assigned x y s q ∧ q (x i) = y i)]
  refine congrArg (eventWeight t μ) (funext fun ω => propext ?_)
  have e (p q : W) : σ (r ω (σ p)) = q ↔ r ω (σ p) = σ q := by
    exact σ.eq_symm_apply.symm
  have a : assigned x y s (σ ∘ r ω ∘ σ) ↔ assigned x y s (r ω) := by
    unfold assigned
    exact forall_congr' fun j => forall_congr' fun hj => by
      change σ (r ω (σ (x j))) = y j ↔ _
      rw [e,sx,sy j hj]
  have b : (σ ∘ r ω ∘ σ) (x i) = y i ↔ r ω (x i) = w := by
    change σ (r ω (σ (x i))) = y i ↔ _
    rw [e,sx,show σ (y i) = w from Equiv.swap_apply_right _ _]
  exact and_congr a b

end Response.Regular
