module

public import Response.Regular.LowTypes
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {A X V E : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype V] [Fintype E] {n : ℕ}

def sample (x : V → X) (h : 0 < Fintype.card V) : Probe.Law X where
  w i := (histogram x i:ℝ)/Fintype.card V
  nonneg i := by positivity
  total := by
    rw [← sum_div,← Nat.cast_sum,Profile.total,div_self (by positivity)]

theorem sample_type (x : V → X) (h : 0 < Fintype.card V) :
    Typical V (sample x h) (histogram x) :=
  fun i => (mul_div_cancel₀ _ (by positivity : (Fintype.card V:ℝ) ≠ 0)).symm

omit [Fintype A] in
theorem sample_fiber (x : V → X) (h : 0 < Fintype.card V) (f : X → A) (a : A) :
    fiber f (sample x h).w a = (histogram (f ∘ x) a:ℝ)/Fintype.card V := by
  apply (eq_div_iff (by positivity : (Fintype.card V:ℝ) ≠ 0)).mpr
  rw [mul_comm]
  have z := empirical_sum _ x (sample_type x h) (fun u => if f u = a then 1 else 0)
  simpa only [hist_sum,Function.comp_apply,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Probe.avg,mul_ite,mul_one,mul_zero,fiber] using z.symm

omit [Fintype A] in
theorem sample_reverse (w : E × Bool → A) {τ : A → A} (inv : Function.Involutive τ)
    (σ : Perm (E × Bool)) (ok : ∀ i, τ (w (σ (i,false))) = w (σ (i,true))) (a : A) :
    histogram w (τ a) = histogram w a := by
  have e : w ∘ σ = dup τ (fun i => w (σ (i,false))) := by
    funext z
    rcases z with ⟨i,b⟩
    cases b
    · rfl
    · exact (ok i).symm
  rw [← histogram_comp w σ,e,dup_hist _ inv,dup_hist _ inv,inv a,add_comm]

theorem reversible (φ : E × Bool ≃ V × Fin (n+1)) (f : X → Fin (n+1) → A)
    {τ : A → A} (inv : Function.Involutive τ) (x : V → X) (h : 0 < Fintype.card V)
    (σ : Perm (E × Bool))
    (ok : ∀ i, τ (labels φ f x (σ (i,false))) = labels φ f x (σ (i,true))) (a : A) :
    (inducedLaw f (sample x h)).w (τ a) = (inducedLaw f (sample x h)).w a := by
  have t := label_type φ f (sample_type x h)
  have size : 0 < Fintype.card (E × Bool) := by
    rw [Fintype.card_congr φ,Fintype.card_prod,Fintype.card_fin]
    positivity
  apply mul_left_cancel₀ (show (Fintype.card (E × Bool):ℝ) ≠ 0 by positivity)
  rw [← t,← t,sample_reverse _ inv σ ok a]

end Response.Regular.Low
