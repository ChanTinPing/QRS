module

public import BookPrivateCavitySameMReservoirRelativeParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology
open Filter Set

theorem ternary_reservoir_even_parity_uniform
    {E V K : ℕ→Type*} [∀ n,DecidableEq (E n)] [∀ n,DecidableEq (K n)]
    [∀ n,DecidableEq (V n)] [∀ n,Fintype (V n)]
    (L : ∀ n,Finset (E n)) (A : ∀ n,Finset (K n)) (C : ∀ n,K n→Finset (E n))
    (u v : ∀ n,E n→V n) (hUV : ∀ n e,e∈L n → u n e≠v n e)
    (p S₀ : ∀ n,Finset (V n)) (heven : ∀ n,(p n).card%2=0)
    (hV : ∀ n,0<Fintype.card (V n))
    (B : ℕ→ℝ)
    (hMax : ∀ n S,(crossingSet (L n) (u n) (v n) S).card≤(crossingSet (L n) (u n) (v n) (S₀ n)).card)
    (hCross : ∀ n (S : Finset (V n)), B n*((min S.card (Fintype.card (V n)-S.card):ℕ):ℝ)≤
      ((crossingSet (L n) (u n) (v n) S).card:ℝ))
    (Δ t : ℕ→ℕ) (a : ℕ→ℝ)
    (ha : ∀ n,0<a n) (hL : ∀ n,0<(L n).card) (ht : ∀ n,t n≤(L n).card)
    (hA : ∀ n, Admissible (Δ n) (L n) (A n) (C n))
    (hF : ∀ n v,v∈L n → Compatible (A n) (C n) {v})
    (hsmall : ∀ n, Real.exp 1*a n*(1+(Δ n:ℝ))≤1/16)
    (hprec : ∀ n,(Real.exp 1)^2*a n*(Δ n:ℝ)≤1/128)
    (hmean : ∀ n,ordinaryMean (L n) (A n) (C n) (a n)=(t n:ℝ))
    (hMass : Tendsto (fun n => ((L n).card:ℝ)*a n) atTop atTop)
    (δ : ℝ) (hδ : 0<δ) (hδπ : δ≤Real.pi) (hδC : 128*Real.exp 1*δ≤1/4)
    (hFar : ∀ n,a n*(1+(Δ n:ℝ))≤(1-Real.cos δ)/512)
    (hT : Tendsto (fun n => Real.sqrt (ordinaryVariance (L n) (A n) (C n) (a n)) *
        (2*((1+Real.exp (-(a n/8)*B n))^Fintype.card (V n)-1)+
          2*Real.exp (-(a n/24)*((L n\crossingSet (L n) (u n) (v n) (S₀ n)).card:ℝ))*
          (1+Real.exp (-(a n/24)*B n))^Fintype.card (V n))) atTop (𝓝 0)) :
    Tendsto (fun n => ((Fintype.card (V n→Bool):ℂ)*
       (paritySizePartition (L n) (A n) (C n) (t n)
         (incidenceBoundary (fun e => {u n e,v n e})) (p n) (fun _ => a n) : ℝ)) /
         exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)) atTop (𝓝 2) := by
  let b (n : ℕ) := Real.sqrt (ordinaryVariance (L n) (A n) (C n) (a n))
  let Z (n : ℕ) := logActivityPartition (L n) (A n) (C n) (a n:ℂ) 0
  let W (n : ℕ) := exactSizeSigned (L n) (A n) (C n) ∅ (a n) (t n)
  let P (n : ℕ) := (Fintype.card (V n→Bool):ℂ)*
       (paritySizePartition (L n) (A n) (C n) (t n)
         (incidenceBoundary (fun e => {u n e,v n e})) (p n) (fun _ => a n) : ℝ)
  let T (n : ℕ) := 2*((1+Real.exp (-(a n/8)*B n))^Fintype.card (V n)-1)+
          2*Real.exp (-(a n/24)*((L n\crossingSet (L n) (u n) (v n) (S₀ n)).card:ℝ))*
          (1+Real.exp (-(a n/24)*B n))^Fintype.card (V n)
  have hs (n : ℕ) : a n*(1+(Δ n:ℝ))≤1/256 := by linarith [hFar n,Real.neg_one_le_cos δ]
  have hZ (n : ℕ) : Z n≠0 := by
    unfold Z logActivityPartition
    simp only [Complex.exp_zero,mul_one]
    exact (reservoir_complex_zero_free (Δ n) (L n) (A n) (C n) (fun _ => (a n:ℂ)) (a n)
      (ha n).le (hA n) (by linarith [hs n]) (fun _ => by simp [Complex.norm_real,abs_of_nonneg (ha n).le])).1
  have hb (n : ℕ) : 0<b n := by
    unfold b
    apply Real.sqrt_pos_of_pos
    have hp : 0<((L n).card:ℝ)*a n/4 := div_pos (mul_pos (by exact_mod_cast hL n) (ha n)) (by norm_num)
    exact hp.trans_le (ordinaryVariance_scale (Δ n) (L n) (A n) (C n) (a n) (ha n).le
      (hA n) (hsmall n) (hprec n) (hF n)).1
  have hE (n : ℕ) : ‖P n-2*W n‖≤‖Z n‖*T n := by
    unfold P W Z T logActivityPartition
    simp only [Complex.exp_zero,mul_one]
    exact reservoir_parity_count_error_no_q (Δ n) (L n) (A n) (C n) (u n) (v n) (hUV n)
      (p n) (S₀ n) (heven n) (hV n) (a n) (B n) (ha n).le (hA n) (hs n) (hF n) (hMax n) (hCross n) (t n) (ht n)
  have hLLT := ordinary_reservoir_local_limit L A C Δ t a ha hL hA hF hsmall hprec hmean hMass δ hδ hδπ hδC hFar
  let limit : ℂ := ((Real.sqrt (2*Real.pi)/(2*Real.pi):ℝ):ℂ)
  have hLim₀ : limit≠0 := by
    unfold limit
    have hp : 0<2*Real.pi := by positivity
    exact_mod_cast (show Real.sqrt (2*Real.pi)/(2*Real.pi)≠0 from ne_of_gt (div_pos (Real.sqrt_pos_of_pos hp) hp))
  exact relative_parity_from_scaled_error Z W P b T hb hZ hE hT limit hLim₀ hLLT

end JSP960.BookPrivateCavity.SameM.Reservoir
