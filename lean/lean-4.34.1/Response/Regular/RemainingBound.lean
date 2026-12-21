module

public import Response.Regular.ExchangeStep
public import Response.Regular.FallingCost
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω W I A : Type} [DecidableEq W] [DecidableEq A] [Fintype W] [DecidableEq I]

omit [DecidableEq I] in
theorem remaining_count {c : W → A} {y : I → W} (inj : Function.Injective y)
    (s : Finset I) (i : I) :
    (remaining c y s i).card = colourSize c (c (y i)) -
      (s.filter fun j => c (y j) = c (y i)).card := by
  let K := univ.filter fun z => c z = c (y i)
  have e : K ∩ s.image y = (s.filter fun j => c (y j) = c (y i)).image y := by
    ext w
    constructor
    · intro h
      obtain ⟨k,h⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(mem_filter.mp k).2⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨m,q⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,q⟩,mem_image_of_mem y m⟩
  change (K \ s.image y).card = K.card - _
  rw [card_sdiff, inter_comm, e, card_image_of_injective _ inj]

theorem remaining_bound {t : Finset Ω} {μ : Ω → ℝ} {r : Ω → W → W} {c : W → A}
    (inv : SwitchInvariant t μ r c) (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    {x y : I → W} (inj : Function.Injective y)
    (separate : ∀ i j, c (x i) ≠ c (y j)) {s : Finset I} {i : I} (hi : i ∉ s) :
    (remaining c y s i).card *
      eventWeight t μ (fun ω => assigned x y (insert i s) (r ω)) ≤
    eventWeight t μ (fun ω => assigned x y s (r ω)) := by
  have e (ω) : assigned x y (insert i s) (r ω) ↔
      assigned x y s (r ω) ∧ r ω (x i) = y i := by
    simp [assigned,and_comm]
  rw [show (fun ω => assigned x y (insert i s) (r ω)) =
    (fun ω => assigned x y s (r ω) ∧ r ω (x i) = y i) from funext fun ω => propext (e ω),
    ← nsmul_eq_mul,← sum_const]
  let f := fun w => eventWeight t μ (fun ω => assigned x y s (r ω) ∧ r ω (x i) = w)
  refine (sum_congr rfl (g:=f) (fun w hw => exchange_step inv inj separate hi hw)).trans_le ?_
  unfold f eventWeight
  rw [sum_comm]
  refine sum_le_sum fun ω hω => ?_
  by_cases a : assigned x y s (r ω)
  · simp only [a,true_and,↓reduceIte,sum_ite_eq]
    split <;> first | exact nn ω hω | exact le_rfl
  · simp [a]

end Response.Regular
