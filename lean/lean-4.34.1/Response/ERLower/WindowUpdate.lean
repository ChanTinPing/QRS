module

public import Response.ERLower.BadSector
@[expose] public section

/-! The quantitative sector inequalities evaluated at the true prior
shape. The remaining terms in the bound are scalar. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k n : ℕ}

theorem scale_log_lower (hk : 2≤k) (hL : 10000≤log k) : 1000 ≤ (k:ℝ)*log k := by
  have h : (2:ℝ)≤k := by exact_mod_cast hk
  nlinarith only [mul_nonneg (show (0:ℝ)≤(k:ℝ)-2 by linarith) (show 0≤log k-10000 by linarith),h,hL]

theorem low_exterior_window (μ : Probe.Law X) (p : X → Letter k)
    (hk : 2≤k) (hL : 10000≤log k) (hn : 1.999*(k:ℝ)*log k ≤ (n:ℝ)+1)
    (hP : ∀ a,0.999/(k:ℝ) ≤ avg μ (fun x => (p x).p a))
    (hS : ∀ a,avg μ (fun x => ((p x).p a)^2) ≤ 0.0001/(k:ℝ)) :
    (∀ a,avg (iid μ (Fin n)) (fun x => (Channel.A (word p x) a)^2) ≤ exp (-3.98*log k)) ∧
    (∀ a b,a≠b → avg (iid μ (Fin n)) (fun x => (Both (word p x) a b)^2) ≤ exp (-7.96*log k)) := by
  have hx : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hL' : 0≤log (k:ℝ) := by linarith
  have hn' : 1.998*(k:ℝ)*log k ≤ (n:ℝ) := by
    linarith only [hn,scale_log_lower hk hL]
  constructor
  · intro a
    refine (A_second_exponential n μ p (hP a) (hS a)).trans (exp_le_exp.mpr ?_)
    have e : -2*(0.999/(k:ℝ))+0.0001/(k:ℝ) = -1.9979/(k:ℝ) := by ring
    rw [e]
    have hh := mul_le_mul_of_nonpos_right hn' (show -1.9979/(k:ℝ)≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hx.le)
    have hE : 1.998*(k:ℝ)*log k*(-1.9979/(k:ℝ)) = -(1.998*1.9979)*log k := by field_simp
    rw [hE] at hh
    linarith only [hh,hL']
  · intro a b hab
    refine (both_second_exponential n μ p hab (hP a) (hP b) (hS a) (hS b)).trans (exp_le_exp.mpr ?_)
    have e : -4*(0.999/(k:ℝ))+4*(0.0001/(k:ℝ)) = -3.9956/(k:ℝ) := by ring
    rw [e]
    have hh := mul_le_mul_of_nonpos_right hn' (show -3.9956/(k:ℝ)≤0 by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hx.le)
    have hE : 1.998*(k:ℝ)*log k*(-3.9956/(k:ℝ)) = -(1.998*3.9956)*log k := by field_simp
    rw [hE] at hh
    linarith only [hh,hL']

theorem sum_prior_shape (q : D → Letter k) (U : D → ℝ) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (d : Fin n → D) (a : Fin k) :
    ((word q d).map (fun p => p.p a)).sum = ((n:ℝ)-∑ i,U (d i))/(k:ℝ) := by
  unfold word
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,hq]
  rw [← sum_div]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem marginal_prior_shape (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p = q d)
    (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ)) (a : Fin k) :
    avg (mixedLaw u v) (fun x => (p x).p a) = (1-avg u U)/(k:ℝ) := by
  rw [avg_mixed]
  have e (d : D) : avg (v d) (fun x => (p x).p a) = (1-U d)/(k:ℝ) := by
    change (meanLetter (v d) p).p a = _
    rw [hc,hq]
  simp_rw [e,div_eq_mul_inv,scale_right,avg_sub,avg_const]

def cavityOutput (u : Probe.Law D) (v : D → Probe.Law X) (p : X → Letter k) (q : D → Letter k) (n : ℕ) :=
  avg (iid (disintegration u v) (Fin n)) (fun z => tiltedSquare (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)))

theorem cavityOutput_nn (u : Probe.Law D) (v : D → Probe.Law X) (p : X → Letter k) (q : D → Letter k) (n : ℕ) :
    0≤cavityOutput u v p q n := by
  apply Probe.nonneg
  intro z
  unfold tiltedSquare
  exact mul_nonneg (div_nonneg (channel_z_mem _).1 (channel_z_mem _).1) (sum_nonneg (fun _ _ => sq_nonneg _))

def goodWindowPrice (k j : ℕ) : ℝ :=
  (j:ℝ)*headPrice (exp (-0.98*log k)) (exp (-3.98*log k)) (exp (-7.96*log k)) k /
    (exp (-1.05*log k)*exp (-1.01*log k)) +
    (2/exp (-1.01*log k))*(j:ℝ)*(k:ℝ)^4*exp (-exp (0.9*log k))

def badWindowPrice (k j : ℕ) (mU : ℝ) : ℝ :=
  32*(k:ℝ)*(j:ℝ)^2*(floorPrice k)^j*
    exp (1-0.001*(k:ℝ)*log k+((j:ℝ)-1)*(exp 1-1)*mU)

theorem true_fixed_window (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p = q d)
    (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (hk : 2≤k) (hL : 10000≤log k)
    (hnlo : 1.999*(k:ℝ)*log k ≤ (n:ℝ)+1) (hnhi : (n:ℝ)+1 ≤ 2.001*(k:ℝ)*log k)
    (hμ : avg u U ≤ 0.001)
    (hσ : ∀ a,avg (mixedLaw u v) (fun x => ((p x).p a)^2) ≤ 0.0001/(k:ℝ)) :
    cavityOutput u v p q (n+1) ≤
      (goodWindowPrice k (n+1) + badWindowPrice k (n+1) (avg u U))*inputDefect u v q p := by
  let T := 0.001*(k:ℝ)*log k
  let G := fun d : Fin (n+1) → D => (∑ i,U (d i))≤T
  have hx : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hQ (d : D) (a : Fin k) : (q d).p a≤1/(k:ℝ) := by
    rw [hq]
    exact div_le_div_of_nonneg_right (by linarith [(hU d).1]) hx.le
  have hPlo (a : Fin k) : 0.999/(k:ℝ)≤avg (mixedLaw u v) (fun x => (p x).p a) := by
    rw [marginal_prior_shape u v q p U hc hq]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  have hPhi (a : Fin k) : avg (mixedLaw u v) (fun x => (p x).p a)≤1/(k:ℝ) := by
    rw [marginal_prior_shape u v q p U hc hq]
    exact div_le_div_of_nonneg_right (by linarith [Probe.nonneg u (fun d => (hU d).1)]) hx.le
  obtain ⟨ht,hs⟩ := low_exterior_window (n:=n) (mixedLaw u v) p hk hL hnlo hPlo hσ
  have hF (d : Fin (n+1) → D) : ∀ w ∈ word q d,∀ a,w.p a≤1/(k:ℝ) := by
    intro w hw a
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hQ (d i) a
  have hN (d : Fin (n+1) → D) : ((word q d).length:ℝ)≤2.001*(k:ℝ)*log k := by
    simpa [word] using hnhi
  have hX (d : Fin (n+1) → D) (hg : G d) (a : Fin k) :
      1.998*log k≤((word q d).map (fun w => w.p a)).sum := by
    rw [sum_prior_shape q U hq]
    apply (le_div_iff₀ hx).mpr
    unfold G T at hg
    push_cast
    nlinarith only [hnlo,hg]
  have hgood := good_sector_update u v q p hc G (exp_pos _).le (exp_pos _).le (exp_pos _)
    (fun d hd => typical_prior_norm _ hk hL (hN d) (hF d) (hX d hd))
    (fun d _ => typical_prior_valid _ hk hL (hN d) (hF d))
    ht hs hk hL hnhi hPhi hσ hQ
  have hbad := bad_prior_variation (n:=n) u v U q p hk hQ hU T
  unfold cavityOutput
  have he : avg (iid (disintegration u v) (Fin (n+1))) (fun z => tiltedSquare
      (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z))) ≤
      avg (iid (disintegration u v) (Fin (n+1))) (fun z => if G (Prod.fst ∘ z) then
        tiltedSquare (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)) else 0) +
      avg (iid (disintegration u v) (Fin (n+1))) (fun z => if T≤∑ i,U (z i).1 then
        tiltedSquare (word p (Prod.snd ∘ z)) (word q (Prod.fst ∘ z)) else 0) := by
    rw [← Probe.add]
    apply Probe.mono
    intro z
    by_cases h : G (Prod.fst ∘ z)
    · rw [ite_eq_left h]
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (div_nonneg (channel_z_mem _).1 (channel_z_mem _).1)
          (sum_nonneg fun _ _ => sq_nonneg _)
      · exact le_rfl
    · rw [ite_eq_right h]
      have h' : T≤∑ i,U (z i).1 := (le_of_not_ge h)
      rw [ite_eq_left h',zero_add]
  refine (he.trans (add_le_add hgood hbad)).trans_eq ?_
  simp only [goodWindowPrice,badWindowPrice,Nat.cast_succ,T]
  ring_nf

end Response.ERLower

#print axioms Response.ERLower.true_fixed_window
