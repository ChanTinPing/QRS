module

public import RegularNearWindow
public import RegularPairLimit
@[expose] public section

open Finset Real Filter Topology Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

private theorem first_le_second {I : Type} [Fintype I] [DecidableEq I]
    (f : Perm I → ℝ) (N : ℕ) (R : ℝ) :
    permAvg f / exp (N*R) ≤
      1 + permAvg (fun σ => (f σ)^2) / exp (2*N*R) := by
  have sq : exp (2*N*R) = (exp (N*R))^2 := by rw [mul_assoc,two_mul,exp_add,pow_two]
  have h := Finset.sum_le_sum (s:=univ) (fun σ _ =>
    show f σ / exp (N*R) ≤ 1 + (f σ)^2 / exp (2*N*R) by
      rw [sq,← div_pow]
      nlinarith [sq_nonneg (f σ / exp (N*R) - 1)])
  rw [sum_add_distrib,← Finset.sum_div,← Finset.sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have pos : 0 < (Fintype.card (Perm I) : ℝ) := by positivity
  have b := div_le_div_of_nonneg_right h pos.le
  rw [add_div,div_self pos.ne',div_right_comm,div_right_comm _ (exp (2*N*R))] at b
  exact b

theorem pairCost_eq_avg {d N : ℕ} (E : Ensemble)
    (project : (n : ℕ) → E.Sample n → Config d n) (C : ℝ) :
    pairCost E project C N = permAvg (fun σ => (witness E project C N σ)^2) := by
  have pos : 0 < (Fintype.card (Config d N) : ℝ) := by positivity
  unfold pairCost permAvg witness
  rw [eq_div_iff pos.ne',mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem pairCost_le_messages {n N k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (E : Ensemble) (project : (v : ℕ) → E.Sample v → Config (n+1) v) (C R : ℝ)
    (φ : I × Bool ≃ socket N (n+1))
    (u : Perm (I × Bool) → Finset (Twin.Msg (Fin N) k n))
    (hu : ∀ σ, |witness E project C N (φ.permCongr σ)| ≤ (u σ).card / exp (N*R)) :
    pairCost E project C N ≤ permAvg (fun σ => ((u σ).card:ℝ)^2) / exp (2*N*R) := by
  have sq : exp (2*N*R) = (exp (N*R))^2 := by rw [mul_assoc,two_mul,exp_add,pow_two]
  rw [pairCost_eq_avg]
  unfold permAvg
  rw [← φ.permCongr.sum_comp (fun σ => (witness E project C N σ)^2),
    ← Fintype.card_congr φ.permCongr,div_right_comm _ _ (exp (2*N*R)),
    Finset.sum_div _ _ (exp (2*N*R))]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  rw [sq,← div_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hu σ) 2

private theorem absorb {q a b c e m r C : ℝ}
    (hq : q ≤ a + b*e + m) (ha : a ≤ c + r) (hb : b ≤ 1+q)
    (hc : c ≤ 2*C) (he : 0 ≤ e) (hs : e ≤ 1/2)
    (hm : m ≤ 1) (hr : r ≤ 1) (hn : 0 ≤ q) :
    q ≤ c + (r + (4*C+6)*e + m) := by
  have u := mul_le_mul_of_nonneg_right hb he
  have v := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1+q)
  have w : 1+q ≤ 4*C+6 := by linarith only [hq,ha,hc,u,v,hm,hr]
  linarith only [hq,ha,u,mul_le_mul_of_nonneg_right w he]

private theorem kept_bound {l : Filter ℕ} (F : Ensemble)
    {b : ℕ → ℝ} (mom : F.Moments b l) :
    ∀ᶠ N in l, (∑ ω, F.kept N ω) ≤ 2 := by
  have t : Tendsto (fun N => ∑ ω, F.weight N ω) l (𝓝 1) := by
    simpa using mom 0 ∅ (fun _ => 0)
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with N h
  refine le_trans (sum_le_sum fun ω _ => ?_) h.le
  unfold Ensemble.kept
  split
  · exact le_rfl
  · exact F.nonneg _ _

private theorem decay {a : ℝ} (ha : 0 < a) {d : ℕ} :
    Tendsto (fun N : ℕ => exp (-(N*a))) (admissible d) (𝓝 0) := by
  have top := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const ha
  exact (tendsto_exp_neg_atTop_nhds_zero.comp top).mono_left inf_le_left

set_option maxHeartbeats 600000 in
/-- A low-overlap bound suffices for the error term of `colourable_of_pairings`.
The other two overlap regimes cost an exponentially vanishing error. -/
theorem pairCost_window {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n p, Twin.RateWindow k (n+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧
      ∀ (E : Ensemble) (project : (N : ℕ) → E.Sample N → Config (n+1) N)
        (F : Ensemble) (C₁ C₂ : ℝ) (b : ℕ → ℝ), 0 < C₂ → F.Moments b (admissible (n+1)) →
      ∀ err : ℕ → ℝ, Tendsto err (admissible (n+1)) (𝓝 0) →
      (∀ᶠ N in admissible (n+1), ∃ (m : ℕ) (φ : Fin m × Bool ≃ socket N (n+1))
        (u : Perm (Fin m × Bool) → Finset (Twin.Msg (Fin N) k n)),
        (∀ σ, Twin.MixedCut (groupedNet φ σ) (u σ) j δ ρ) ∧
        (∀ σ, |witness E project C₁ N (φ.permCongr σ)| ≤
          (u σ).card / exp (N*warningRate k (n+1) p)) ∧
        permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
          exp (2*N*warningRate k (n+1) p) ≤ C₂ * (∑ ω, F.kept N ω) + err N) →
      ∃ err' : ℕ → ℝ, Tendsto err' (admissible (n+1)) (𝓝 0) ∧
        ∀ᶠ N in admissible (n+1), pairCost E project C₁ N ≤
          C₂ * (∑ ω, F.kept N ω) + err' N := by
  filter_upwards [Twin.normalized_second_window hd hu ht,eventually_gt_atTop (0:ℕ)]
    with k result hk
  intro n p win
  obtain ⟨j,ρ,pos,good⟩ := result n p win
  refine ⟨j,ρ,pos,?_⟩
  intro E project F C₁ C₂ b hc mom err herr low
  let R := warningRate k (n+1) p
  let e (N : ℕ) := exp (-(N*R/2))
  let m (N : ℕ) := exp (-(N*(0.02/k)))
  have he : Tendsto e (admissible (n+1)) (𝓝 0) := by
    simpa only [e,R,mul_div_assoc] using decay (d:=n+1) (half_pos win.2.1)
  have hm : Tendsto m (admissible (n+1)) (𝓝 0) := decay (by positivity)
  refine ⟨fun N => err N + (4*C₂+6)*e N + m N,?_,?_⟩
  · simpa using (herr.add (he.const_mul (4*C₂+6))).add hm
  filter_upwards [good.filter_mono (show admissible (n+1) ≤ atTop from inf_le_left),low,
    kept_bound F mom,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hm.eventually (gt_mem_nhds zero_lt_one),herr.eventually (gt_mem_nhds zero_lt_one)]
      with N estimate input bound es ms rs
  obtain ⟨i,φ,u,cut,dom,lo⟩ := input
  have q := estimate φ u (Fintype.card_fin N) cut
  have cost := pairCost_le_messages E project C₁ R φ u dom
  refine cost.trans (absorb q lo (first_le_second _ N R) ?_ (exp_pos _).le es.le ms.le rs.le ?_)
  · exact (mul_le_mul_of_nonneg_left bound hc.le).trans_eq (mul_comm _ _)
  · exact cost.trans' (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

/-- The screened two-assignment law supplies the limiting upper constant. -/
theorem pairCost_upper {d : ℕ} (E : Ensemble)
    (project : (N : ℕ) → E.Sample N → Config d N) (F : Ensemble)
    {C₁ C₂ B : ℝ} {b : ℕ → ℝ} (hb : HasSum b B)
    (mom : F.Moments b (admissible d)) (hc : 0 < C₂)
    (bound : ∃ err : ℕ → ℝ, Tendsto err (admissible d) (𝓝 0) ∧
      ∀ᶠ N in admissible d, pairCost E project C₁ N ≤ C₂ * (∑ ω, F.kept N ω) + err N) :
    ∀ z > C₂ * exp (-B), ∀ᶠ N in admissible d, pairCost E project C₁ N < z := by
  obtain ⟨err,he,h⟩ := bound
  intro z hz
  obtain ⟨u,hu,hu'⟩ := exists_between hz
  have t := screen_upper F.weight F.nonneg F.count F.keep b hb mom F.clear (u/C₂)
    ((lt_div_iff₀' hc).mpr hu)
  filter_upwards [h,t,he.eventually (gt_mem_nhds (sub_pos.mpr hu'))] with N cost mass small
  exact cost.trans_lt ((add_lt_add ((lt_div_iff₀' hc).mp mass) small).trans_eq (add_sub_cancel _ _))

#print axioms pairCost_window
#print axioms pairCost_upper
end Response.Regular.PairingLimit
