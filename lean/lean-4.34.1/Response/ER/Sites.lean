module

public import Response.ER.Words
public import Response.ER.Diag
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER
variable {I V : Type} [Fintype I] {k n : ℕ} {d : ℝ} {r : I → ℝ}

theorem product_sites [DecidableEq V] (hk : 2 ≤ k) (hd : 0 ≤ d)
    (hr : ∑ a, r a = 1) (hr' : ∀ a, 0 ≤ r a) (u : I → UnitInterval)
    (m : ℕ) (s : Finset V) (E : Ensemble V k) (x : ℝ) (hx : 0 ≤ x) (he : freeAt E s x) :
    together s (fun _ => d) (fun i => vertexAction hk i r u) (payoff V k m) E =
      (powerMean k m d r u)^s.card * x^(alpha m) := by
  induction s using Finset.induction_on generalizing E x with
  | empty =>
    rw [together_empty,card_empty,pow_zero,one_mul]
    change E.run survives ^ (alpha m) = _
    rw [free_end E he]
  | @insert i s hi ih =>
    have hc (j : V) (_ : j ∈ s) : Commute (vertexAction hk i r u) (vertexAction hk j r u) := by
      unfold vertexAction
      apply act_mix
      intro a _
      apply Commute.symm
      apply act_mix
      exact fun b _ => act_comm _ _
    rw [together_insert hi _ _ hc,mul_apply_eq_comp,card_insert_of_notMem hi,pow_succ]
    apply (flow_apply _ _ _ _).unique
    have hs := (((power_sum hk m hd (u := u) hr hr').mul_left
      (powerMean k m d r u ^ s.card)).mul_right (x^(alpha m)))
    apply hs.congr_fun
    intro j
    rw [power_on_site hk hi r u m j _ _ ih E hx live (by intro t;unfold live;split <;> norm_num)
      (begin_mark hi he)]
    unfold Z
    ring

theorem unary_flow (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 ≤ d)
    (hr : ∑ a, r a = 1) (hr' : ∀ a, 0 ≤ r a) (u : I → UnitInterval) (m : ℕ) :
    flow (n*d) (singleAction hk (uniform n) r u) (payoff (Fin n) k m) (initial univ) =
      powerMean k m d r u ^ n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : flow (n*d) (singleAction hk (uniform n) r u) =
      together (univ : Finset (Fin n)) (fun _ => d) (fun i => vertexAction hk i r u) := by
    change evolve ((n:ℝ)*d) (((n:ℝ)*d) • singleAction hk (uniform n) r u) = _
    simp only [together,singleAction,uniform,Finset.smul_sum,smul_smul,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,show (n:ℝ)*d*(1/n)=d by field_simp]
  rw [he,product_sites hk hd hr hr' u m univ _ 1 zero_le_one free_start,
    Real.one_rpow,mul_one,card_univ,Fintype.card_fin]

theorem survival_bound (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 ≤ d)
    (hr : ∑ a, r a = 1) (hr' : ∀ a, 0 ≤ r a) (u : I → UnitInterval) (m : ℕ) :
    exp (n*d/2*(meanScalar k m r u-1)) * (exp (-(d/2)) * colorProb k n d) ≤
      powerMean k m d r u ^ n := by
  apply le_trans (mul_le_mul_of_nonneg_left (graph_bound hn hd k m) (exp_pos _).le)
  rw [← unary_flow hk hn hd hr hr' u m]
  exact slots_bound hk u (uniform_total hn) hr (fun i => by unfold uniform; positivity) hr'
    m (by positivity) (initial univ)

end Response.ER
