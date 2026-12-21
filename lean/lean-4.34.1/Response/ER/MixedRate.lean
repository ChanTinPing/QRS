module

public import Response.ER.PairCost
public import Response.ER.PoissonMatrix
@[expose] public section
open Finset Real Response.Overlap
noncomputable section
namespace Response.ER.Profile
open Probe
variable {C : Type} [Fintype C] {k d : ℝ} {p : Probe.Law (C × C)} {X : C → C → ℝ}

theorem colour_entropy (hk : 0 < k) (hk' : k = Fintype.card C)
    (h : ∀ i, Row k (X i)) (hp : ∀ i j, p.w (i,j) = X i j/k) :
    entropy p = 2*log k - (∑ i, rel k (X i))/k := by
  have he (i : C) : ∑ j, p.w (i,j) * log (p.w (i,j)) =
      (rel k (X i) - 2*log k)/k := by
    have hf (j : C) : p.w (i,j) * log (p.w (i,j)) =
        (X i j * log (X i j) - X i j * log k)/k := by
      rw [hp]
      rcases (h i).nn j |>.eq_or_lt with hz|hz
      · simp [← hz]
      rw [log_div hz.ne' hk.ne']
      ring
    simp only [hf,← sum_div,sum_sub_distrib,← sum_mul,(h i).total,(h i).entropy hk]
    ring
  rw [entropy,Fintype.sum_prod_type]
  simp only [he,← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← hk']
  field_simp
  ring

open Response.Overlap.Shift

theorem colour_average (hk : 0 < k) (hk' : k = Fintype.card C) (hd : 0 ≤ d)
    {Y : ℕ → C → C → ℝ} {q : ℕ → Probe.Law (C × C)}
    (h : ∀ i, Rows k d (fun n => Y n i) (X i))
    (hq : ∀ n i j, (q n).w (i,j) = Y n i j/k) :
    HasSum (fun n => poissonMass d n * entropy (q n))
      (2*log k - (∑ i, averageCost k d (fun n => Y n i))/k) := by
  have he := hasSum_sum (s := univ) (fun i _ => (h i).entropy_sum hk hd)
  have ht := (mass_total hd).mul_right (2*log k)
  rw [one_mul] at ht
  rw [div_eq_mul_inv]
  apply (ht.sub (he.mul_right k⁻¹)).congr_fun
  intro n
  rw [colour_entropy hk hk' (fun i => (h i).row n) (hq n)]
  simp only [← mul_sum]
  ring

theorem mixed_rate {δ : ℝ} {Y : ℕ → C → C → ℝ} {q : ℕ → Probe.Law (C × C)}
    (H : Window k d) (h : Bistochastic X) (hk : k = Fintype.card C)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100*exp 2*δ ≤ 0.05)
    (hb : 512 ≤ δ^2*log k)
    (hl : ∃ i j, δ ≤ X i j) (hr : ∃ i, ∀ j, X i j ≤ 1-δ)
    (hY : ∀ n i, Row k (Y n i))
    (hmix : ∀ i j, HasSum (fun n => poissonMass d n * ((n:ℝ)/d*Y n i j)) (X i j))
    (hp : ∀ i j, p.w (i,j) = X i j/k)
    (hq : ∀ n i j, (q n).w (i,j) = Y n i j/k) :
    (∑' n, poissonMass d n * entropy (q n)) + d/2 * pairingRate p ≤
       2 * ordinary k d - 0.4/k := by
  have hk' : 2 < k := by linarith [H.size]
  have hy (i : C) : Rows k d (fun n => Y n i) (X i) :=
    ⟨fun n => hY n i,⟨hk,h.nn i,h.row i⟩,hmix i⟩
  rw [(colour_average (by linarith) hk H.nn hy hq).tsum_eq,rate_eq h hk' hp d]
  have hg := Shift.gap H h hk hδ hu ht hb hl hr hY hmix
  simp only [score,sum_add_distrib,sum_neg_distrib,add_div,neg_div] at hg
  unfold ordinary
  linarith
end Response.ER.Profile
#print axioms Response.ER.Profile.mixed_rate

open Finset Real Filter
open scoped Topology
noncomputable section
namespace Response.ER.Profile
open Probe
variable {C : Type} [Fintype C] {p : Probe.Law (C × C)} {P : ℕ → Probe.Law (C × C)}

theorem legal_tendsto (h : ∀ a, Tendsto (fun n => (P n).w a) atTop (𝓝 (p.w a))) (a : C × C) :
    Tendsto (fun n => legalMass (P n) a) atTop (𝓝 (legalMass p a)) :=
  ((tendsto_const_nhds.sub (tendsto_finsetSum _ (fun j _ => h (a.1,j)))).sub
    (tendsto_finsetSum _ (fun i _ => h (i,a.2)))).add (h a)

theorem toll_tendsto (h : ∀ a, Tendsto (fun n => (P n).w a) atTop (𝓝 (p.w a)))
    (t : ℝ) :
    Tendsto (fun n => avg (P n) (toll (P n) t)) atTop (𝓝 (avg p (toll p t))) := by
  classical
  unfold avg toll
  apply tendsto_finsetSum
  intro a _
  exact (h a).mul (((legal_tendsto h a).add tendsto_const_nhds).log
    (add_pos_of_nonneg_of_pos (legal_nn p a) (exp_pos _)).ne')

theorem price_tendsto (h : ∀ a, 0 < legalMass p a) :
    Tendsto (fun t => avg p (toll p t)) atTop (𝓝 (pairingRate p)) := by
  unfold pairingRate avg toll
  apply tendsto_finsetSum
  intro a _
  apply tendsto_const_nhds.mul
  have he : Tendsto (fun t => legalMass p a + exp (-t)) atTop (𝓝 (legalMass p a)) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_add (legalMass p a))
  exact he.log (h a).ne'
end Response.ER.Profile
