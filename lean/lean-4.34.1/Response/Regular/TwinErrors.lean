module

public import Response.Regular.TwinSettings
@[expose] public section

open Finset Real Filter Topology Equiv
open Response.Regular.Residual Response.Regular.Coloured
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {k n j : ℕ} {δ ρ : ℝ} (S : Settings k n j δ ρ)

def family {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {p η : ℝ} {g : FixedInput (Fin k) n p} (P : StarProfile V E g η)
    (φ : E × Bool ≃ V × Fin (n+1)) :=
  let N := Fintype.card V
  restricted P φ δ (radius S.α N) (isolatedFloor k N) S.L (S.α*N) (S.τ*N)

include S in
theorem cuts (hk : 0 < k) :
    ∀ᶠ N : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {p η : ℝ} {g : FixedInput (Fin k) n p} (P : StarProfile V E g η)
      (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
      exp η-1 ≤ min δ (1/((j:ℝ)+1))/2 →
      ∀ σ, Cut P (groupedNet φ σ) (family S P φ σ) j δ ρ := by
  filter_upwards [S.check hk,eventually_gt_atTop (0:ℕ)] with N h pos
  intro V E _ _ _ p η g P φ card e σ
  subst N
  obtain ⟨hb,cost,bit,r⟩ := h
  have t := S.tp
  refine satisfies P φ σ S.lp hb (by positivity) ?_ ?_ r ?_
  · rw [Fintype.card_prod,Fintype.card_fin]; exact cost
  · rw [Fintype.card_prod,Fintype.card_fin]; exact bit
  rw [show (k:ℝ)/Fintype.card V * (2*(S.τ*Fintype.card V)) = 2*k*S.τ by field_simp]
  linarith only [e,S.tiny]

include S in
theorem errors (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 4000*(k:ℝ)/N +
      K*N/((S.τ*N)^2/(2*k)) + 2*(branches ((n:ℝ)+1) (2*S.L)/density k)/(S.α*N) +
      exp (N*(-S.α/16)) ≤ c/2 := by
  let a := 4000*(k:ℝ) + K*2*k/S.τ^2 + 2*(branches ((n:ℝ)+1) (2*S.L)/density k)/S.α
  have u := S.ap
  have v := S.tp
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (by positivity : 0 < S.α/16)
  have z := (inverse_size (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)).const_mul a
  have e := z.add (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t))
  rw [mul_zero,add_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds (by positivity : 0 < c/2)),
    eventually_gt_atTop (0:ℕ)] with N h pos
  refine le_trans (le_of_eq ?_) h.le
  change _ = a * (N:ℝ)⁻¹ + exp (-(N*(S.α/16)))
  congr 1
  · unfold a
    field_simp
  · congr 1; ring

end Response.Regular.Twin
