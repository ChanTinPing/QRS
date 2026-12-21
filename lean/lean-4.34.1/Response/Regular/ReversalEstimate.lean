module

public import Response.Regular.GroupedNet
public import Response.ER.Symmetric
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

def reversalKernel (u : A → ℝ) (q : ℝ) (a b : A × A) :=
  if a.swap = b then q / (u a.1 * u b.1) else 0

def tapeError (E A : Type) [Fintype E] [Fintype A] (δ : ℝ) :=
  ((Fintype.card (E × Bool):ℝ)+1)^Fintype.card (A × A) * exp (Fintype.card E * δ)

theorem reversal_estimate (u : A → ℝ) (hu : ∀ a, 0 < u a) {q : ℝ} (hq : 0 < q)
    (w : E × Bool → A × A) (l : Probe.Law (A × A))
    (ht : Typical (E × Bool) l (histogram w))
    {δ : ℝ} (cap : ∀ a, l.w a * q ≤ exp δ * (u a.1 * u a.2)) :
    shuffled w (edgeWeight (reversalKernel u q)) ≤ tapeError E A δ := by
  have n (a b) : 0 ≤ reversalKernel u q a b := by
    unfold reversalKernel
    split
    · exact div_nonneg hq.le (mul_nonneg (hu _).le (hu _).le)
    · exact le_rfl
  have sym (a b) : reversalKernel u q a b = reversalKernel u q b a := by
    have h : a.swap = b ↔ b.swap = a := ⟨fun e => by rw [← e]; simp,fun e => by rw [← e];simp⟩
    simp only [reversalKernel,h,mul_comm (u a.1)]
  have rows (a) : ∑ b, l.w b * reversalKernel u q a b ≤ exp δ := by
    simp only [reversalKernel,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (mul_pos (hu _) (hu _))).mpr (by
      simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm (u a.2)] using cap a.swap)
  simpa only [Probe.avg_const,tapeError] using
    symmetric_bound l w ht _ (fun _ => δ) n sym rows

omit [DecidableEq E] in
theorem reversal_weight (u : A → ℝ) (hu : ∀ a, 0 < u a) (q : ℝ)
    (w : E × Bool → A × A) :
    (∏ i, u (w i).1) * edgeWeight (reversalKernel u q) w =
      q^Fintype.card E * compatible Prod.swap w := by
  unfold compatible edgeWeight
  rw [Fintype.prod_prod_type,← prod_mul_distrib,← card_univ,← prod_const,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_bool,reversalKernel]
  split
  · have a := hu (w (i,false)).1
    have b := hu (w (i,true)).1
    field_simp
  · ring

theorem reversal_probability (u : A → ℝ) (hu : ∀ a, 0 < u a) {q : ℝ} (hq : 0 < q)
    (w : E × Bool → A × A) (l : Probe.Law (A × A))
    (ht : Typical (E × Bool) l (histogram w))
    {δ : ℝ} (cap : ∀ a, l.w a * q ≤ exp δ * (u a.1 * u a.2)) :
    q^Fintype.card E * shuffled w (compatible Prod.swap) ≤
    (∏ i, u (w i).1) * tapeError E A δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reversal_estimate u hu hq w l ht cap)
    (prod_nonneg fun _ _ => (hu _).le))
  unfold shuffled
  rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  have e := reversal_weight u hu q (w ∘ σ)
  rw [show (∏ i, u ((w ∘ σ) i).1) = ∏ i, u (w i).1 from
    Equiv.prod_comp σ (fun i => u (w i).1)] at e
  exact e.ge

end Response.Regular
