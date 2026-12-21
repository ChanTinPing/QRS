module

public import Response.ERLower.PriceDegree
@[expose] public section

/-! Quantitative low-information contraction for the real cavity
recursion, including the good sector and both kinds of rare tails. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k : ℕ}

theorem low_mean_numeric (u : Probe.Law D) (U : D → ℝ) (hk : 2≤k) (hL : 10000≤log k)
    (hU : avg u U ≤ 1/((k:ℝ)-1)) : avg u U≤0.001 := by
  have hk' := huge_k_real hk hL
  exact hU.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem low_cavity_contraction (d : ℝ) (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p=q d)
    (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (hk : 2≤k) (hL : 10000≤log k) (hμ : avg u U≤1/((k:ℝ)-1))
    (hdl : 1.9999*(k:ℝ)*log k≤d) (hdh : d≤2.0001*(k:ℝ)*log k)
    (hσ : ∀ a,avg (mixedLaw u v) (fun x => ((p x).p a)^2)≤0.0001/(k:ℝ)) :
    lowPoissonOutput d u v p q≤exp (-0.8*log k)*inputDefect u v q p := by
  have hd : 0≤d := le_trans (mul_nonneg (by positivity) (show 0≤log (k:ℝ) by linarith)) hdl
  have hμ₀ : 0≤avg u U := Probe.nonneg _ (fun d => (hU d).1)
  have H := low_poisson_from_scalar d hd u v q p U hc hU hq hk hL (low_mean_numeric u U hk hL hμ) hσ
    (c₁:=0.75*exp (-0.8*log k)) (c₂:=0.25*exp (-0.8*log k)) (by positivity)
    (fun j _ hj => (add_le_add (good_price_numeric hk hL hj) (bad_price_numeric hk hL hj hμ₀ hμ)).trans_eq (by ring))
    (two_degree_prices hk hL hdl hdh)
  exact H.trans_eq (by ring)

theorem low_fixed_contraction (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p=q d)
    (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (hk : 2≤k) (hL : 10000≤log k) (hμ : avg u U≤1/((k:ℝ)-1))
    {j : ℕ} (hlo : 1.999*(k:ℝ)*log k≤(j:ℝ)) (hhi : (j:ℝ)≤2.001*(k:ℝ)*log k)
    (hσ : ∀ a,avg (mixedLaw u v) (fun x => ((p x).p a)^2)≤0.0001/(k:ℝ)) :
    cavityOutput u v p q j≤0.75*exp (-0.8*log k)*inputDefect u v q p := by
  have hμ₀ : 0≤avg u U := Probe.nonneg _ (fun d => (hU d).1)
  have hC := (add_le_add (good_price_numeric hk hL hhi) (bad_price_numeric hk hL hhi hμ₀ hμ)).trans_eq
    (show 0.5*exp (-0.8*log k)+0.25*exp (-0.8*log k)=0.75*exp (-0.8*log k) by ring)
  cases j with
  | zero =>
    have H := scale_log_lower hk hL
    norm_num at hlo
    nlinarith only [hlo,H]
  | succ n =>
    have H := true_fixed_window (n:=n) u v q p U hc hU hq hk hL
      (by simpa only [Nat.cast_succ] using hlo) (by simpa only [Nat.cast_succ] using hhi)
      (low_mean_numeric u U hk hL hμ) hσ
    exact H.trans (mul_le_mul_of_nonneg_right hC (Probe.nonneg _ (fun d =>
      Probe.nonneg _ (fun x => sum_nonneg (fun _ _ => sq_nonneg _)))))

def fullInputDefect (u : Probe.Law D) (v : D → Probe.Law X) (q : D → Letter k) (p : X → Letter k) :=
  avg u (fun d => avg (v d) (fun x =>
    normChange (p x) (q d) + (wildProb (p x)-wildProb (q d))^2))

theorem hard_le_full (u : Probe.Law D) (v : D → Probe.Law X) (q : D → Letter k) (p : X → Letter k) :
    inputDefect u v q p≤fullInputDefect u v q p :=
  Probe.mono _ (fun d => Probe.mono _ (fun x => le_add_of_nonneg_right (sq_nonneg _)))

theorem point_eq_zero_of_avg_zero {Y : Type} [Fintype Y] (μ : Probe.Law Y) (f : Y → ℝ)
    (h : ∀ y,0≤f y) (havg : avg μ f=0) {y : Y} (hy : 0<μ.w y) : f y=0 := by
  have H := single_le_sum (s:=(univ : Finset Y)) (f:=fun z => μ.w z*f z)
    (fun z _ => mul_nonneg (μ.nonneg z) (h z)) (mem_univ y)
  change μ.w y*f y≤avg μ f at H
  rw [havg] at H
  exact le_antisymm (nonpos_of_mul_nonpos_right H hy) (h y)

theorem low_cavity_no_disclosure (d : ℝ) (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p=q d)
    (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (hk : 2≤k) (hL : 10000≤log k) (hμ : avg u U≤1/((k:ℝ)-1))
    (hdl : 1.9999*(k:ℝ)*log k≤d) (hdh : d≤2.0001*(k:ℝ)*log k)
    (hσ : ∀ a,avg (mixedLaw u v) (fun x => ((p x).p a)^2)≤0.0001/(k:ℝ))
    (hFixed : lowPoissonOutput d u v p q=fullInputDefect u v q p) :
    ∀ r x,0<u.w r → 0<(v r).w x → p x=q r := by
  have hH (r : D) (x : X) : 0≤normChange (p x) (q r) := sum_nonneg (fun _ _ => sq_nonneg _)
  have hN : 0 ≤ inputDefect u v q p := Probe.nonneg _ (fun r => Probe.nonneg _ (hH r))
  have hF := hard_le_full u v q p
  have hC : exp (-0.8*log k)<1 := exp_lt_one_iff.mpr (by linarith)
  have h0 := low_stationary_zero _ _ _ _ (hN.trans hF) hF (exp_pos _).le hC hFixed
    (low_cavity_contraction d u v q p U hc hU hq hk hL hμ hdl hdh hσ)
  have hD : inputDefect u v q p=0 := le_antisymm (hF.trans_eq h0) hN
  intro r x hr hx
  have h₁ := point_eq_zero_of_avg_zero u (fun r => avg (v r) (fun x => normChange (p x) (q r)))
    (fun r => Probe.nonneg _ (hH r)) hD hr
  have h₂ := point_eq_zero_of_avg_zero (v r) (fun x => normChange (p x) (q r)) (hH r) h₁ hx
  have he (a : Fin k) : (p x).p a=(q r).p a := by
    have h := single_le_sum (s:=(univ : Finset (Fin k))) (f:=fun b => ((p x).p b-(q r).p b)^2)
      (fun b _ => sq_nonneg _) (mem_univ a)
    change ((p x).p a-(q r).p a)^2≤normChange (p x) (q r) at h
    rw [h₂] at h
    nlinarith only [h]
  cases hp : p x
  cases hq' : q r
  simp only [hp,hq'] at he ⊢
  congr 1
  exact funext he

end Response.ERLower

#print axioms Response.ERLower.low_cavity_contraction
#print axioms Response.ERLower.low_fixed_contraction
#print axioms Response.ERLower.low_cavity_no_disclosure
