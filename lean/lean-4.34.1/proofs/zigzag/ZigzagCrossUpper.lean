module

public import ZigzagCrossBudget
@[expose] public section

/-! Finite upper bound for the effective interaction in VII (3).
The explicit remainder is uniform over both placements. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

private theorem price_bound {t u T δ : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ T-t)
    (hd : T-t ≤ δ) (hu : 0 ≤ u) (hv : u ≤ δ) :
    t^2 - 2*t*u + u^2/2 ≤ T^2 + 4*δ^2 := by
  have h : (T-t+u)^2 ≤ (2*δ)^2 :=
    pow_le_pow_left₀ (add_nonneg ht hu) (by linarith only [hd,hv]) _
  linarith only [h,sq_nonneg u,mul_nonneg hT (add_nonneg ht hu)]

private theorem forced_bound {w g F t u T δ : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hF : w ≤ 2*F) (ht : 0 ≤ T-t) (hd : T-t ≤ δ) (hu : 0 ≤ u) (hv : u ≤ δ) :
    -(w-2*g)*t + (w-g)*u ≤ -(w-2*g)*T + 4*F*δ := by
  linarith only [mul_nonneg hg ht,mul_nonneg hg hu,mul_le_mul_of_nonneg_left hd hw,
    mul_le_mul_of_nonneg_left hv hw,mul_le_mul_of_nonneg_right hF (ht.trans hd)]

variable {n b k f : ℕ} {P Q : Finset (Block n)} {V V' : Block n}

def leadingInteraction (P Q : Finset (Block n)) (V V' : Block n) (b : ℕ) (β T : ℝ) :=
  let C := V ∩ V'
  let g := ((internal P ∩ internal Q).card:ℝ)
  let w := ((internal P ∩ inside V').card:ℝ) + (internal Q ∩ inside V).card
  let j := ((topBlocks P b ∩ topBlocks Q b).card:ℝ)
  let k := ((containedTop P C b).card:ℝ) + (containedTop Q C b).card
  g*log 2 - (w-2*g)*T + (C.card.choose 2:ℝ)*T^2 +
    β^2*expected C.card b - β*(k-2*j)

def crossRemainder (x b k f : ℕ) :=
  let δ := topTilt x k b*k*(b.choose 2:ℝ)/(ER.pairs x).card
  4*f*δ + 4*(x.choose 2:ℝ)*δ^2

set_option maxHeartbeats 800000 in
theorem interaction_upper (hb : 2 ≤ b) (hx : b ≤ V.card) (hk : 0 < k)
    (pf : (internal P).card = f) (qf : (internal Q).card = f) (V' : Block n) :
    let x := V.card
    let β := topTilt x k b
    let z := 1-exp (-β)
    let T := (f:ℝ)/(ER.pairs x).card
    let t := lowSingleField x k b f 1/2 + edgePrice b x z
    let u := edgePrice b (V ∩ V').card (z^2)
    residueInteraction P Q V V' b β z t u ≤
      leadingInteraction P Q V V' b β T + crossRemainder x b k f := by
  intro x β z T t u
  let C := V ∩ V'
  have hc : C.card ≤ x := card_le_card inter_subset_left
  obtain ⟨hz,hβ,ht,hd,hu,hv⟩ := edge_budget hb hx hk f hc
  let w := ((internal P ∩ inside V').card:ℝ) + (internal Q ∩ inside V).card
  let g := ((internal P ∩ internal Q).card:ℝ)
  have hw : w ≤ 2*f := by
    have hp' : (internal P ∩ inside V').card ≤ f := (card_le_card inter_subset_left).trans_eq pf
    have hq' : (internal Q ∩ inside V).card ≤ f := (card_le_card inter_subset_left).trans_eq qf
    rw [two_mul]
    unfold w
    exact_mod_cast Nat.add_le_add hp' hq'
  have h₁ := forced_bound (g:=g) (w:=w) (by unfold w; positivity) (by unfold g; positivity) hw ht hd hu hv
  have h₂ := mul_le_mul_of_nonneg_left (price_bound (T:=T) (by unfold T; positivity) ht hd hu hv)
    (Nat.cast_nonneg (α:=ℝ) (C.card.choose 2))
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hβ 2)
    (show 0 ≤ expected C.card b by unfold expected; positivity)
  have h₄ : (C.card.choose 2:ℝ) ≤ x.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hc
  have h₅ := mul_le_mul_of_nonneg_right h₄
    (sq_nonneg (β*k*(b.choose 2:ℝ)/(ER.pairs x).card))
  unfold residueInteraction leadingInteraction crossRemainder
  simp only [inside_size]
  simp only [w,g,t,u,T,C,z,β,x,div_eq_mul_inv] at h₁ h₂ h₃ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₅]

#print axioms interaction_upper
end Response.Zigzag.Replica.FibreRepair
