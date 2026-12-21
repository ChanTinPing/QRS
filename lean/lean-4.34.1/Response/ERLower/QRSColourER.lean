module

public import Response.ERLower.QRSColourBaseline
public import Response.ERLower.QRSColourPoisson
@[expose] public section

/-! Genuine ordinary ER star response. The complete Poisson
distribution stays in the theorem; it is not a fixed-degree proxy. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

variable {I : Type} [Fintype I] {k : ℕ}

def symmetricCavityPrior (hk : 2≤k) {n : ℕ} (p₀ : I → Letter k) (y : Fin n → I) :=
  normalizedLetter (oldWord p₀ y) (some ⟨0,by omega⟩)

omit [Fintype I] in
theorem symmetric_cavity_exact (hk : 2≤k) (p₀ : I → Letter k) (u : I → ℝ)
    (hu : ∀ i a,(p₀ i).p a=u i) {n : ℕ} (y : Fin n → I) (a : Fin k) :
    normalizedLetter (oldWord p₀ y) (some a)=symmetricCavityPrior hk p₀ y := by
  unfold symmetricCavityPrior
  apply colour_prior_symmetric
  intro p hp b b'
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  subst p
  exact (hu _ b).trans (hu _ b').symm

def erStar (d : ℝ) (p p₀ : I → Letter k) (v : I → ℝ) :=
  ∑' n, poissonMass d n*degreeStar n p p₀ v

def erCavityRead (hk : 2≤k) (p p₀ : I → Letter k) (v c u : I → ℝ)
    (n : ℕ) :=
  mixedEnergy k c u (fun i => (p i).p)
    (degreeWeight (n:=n) p p₀ v) (symmetricCavityPrior hk p₀) (degreeOut p)

theorem actual_er_star_variation (hk : 2≤k) {d : ℝ} (hd : 0≤d)
    (p p₀ : I → Letter k) (v c u : I → ℝ)
    (hu : ∀ i a,(p₀ i).p a=u i)
    (hb : Balanced c u (fun i => (p i).p)) :
    HasDerivAt (fun t : ℝ => erStar d p p₀ (fun i => v i+t*c i))
      (d*(∑' n,poissonMass d n*erCavityRead hk p p₀ v c u n)) 0 := by
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  let a : Fin k := ⟨0, by omega⟩
  have hU (i : I) : (1/2:ℝ)≤1-(p₀ i).p a := by
    have hs := (p₀ i).sub
    simp_rw [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hnon : 0≤u i := by simpa only [hu] using (p₀ i).nn a
    have h := (mul_le_mul_of_nonneg_right hK hnon).trans hs
    rw [hu]
    linarith
  have hF (n : ℕ) (x : Fin n → I) : |degreeRead p p₀ x|≤2*(4:ℝ)^n := by
    convert degreeRead_exp_envelope p p₀ (r:=1/2) (by norm_num) (by norm_num) a hU n x using 1; norm_num
  let C := 1+∑ i, (|v i|+|c i|)
  have hC : 1≤C := le_add_of_nonneg_right (sum_nonneg (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hvc (i : I) : |v i|+|c i|≤C :=
    (single_le_sum (fun j _ => add_nonneg (abs_nonneg (v j)) (abs_nonneg (c j))) (mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num))
  have H := poisson_response_deriv (fun _ => degreeRead p p₀) v c hd hC (by norm_num) (by norm_num) hvc hF
  have hD (n : ℕ) :
      markedResponse (@degreeRead I k (n+1) p p₀) v c = (n+1:ℝ)*erCavityRead hk p p₀ v c u n := by
    have hm := response_deriv (@degreeRead I k (n+1) p p₀) v c 0
    simp only [zero_mul,add_zero] at hm
    exact hm.unique (actual_regular_star_variation (n:=n) p p₀ v c u (symmetricCavityPrior hk p₀)
      hu (symmetric_cavity_exact hk p₀ u hu) hb)
  have h0 : markedResponse (@degreeRead I k 0 p p₀) v c=0 := by simp [markedResponse]
  have hs := (hasSum_nat_add_iff' 1).mpr H.2.hasSum
  simp only [Finset.sum_range_one,h0,mul_zero,sub_zero] at hs
  have he : (∑' n,poissonMass d n*markedResponse (@degreeRead I k n p p₀) v c) =
      d*(∑' n,poissonMass d n*erCavityRead hk p p₀ v c u n) := calc
    _ = (∑' n,poissonMass d (n+1)*markedResponse (@degreeRead I k (n+1) p p₀) v c) := hs.tsum_eq.symm
    _ = (∑' n,poissonMass d (n+1)*((n:ℝ)+1)*erCavityRead hk p p₀ v c u n) := by
      apply tsum_congr
      intro n
      rw [hD]
      ring
    _ = _ := degree_mark_poisson_shift d _
  rw [← he]
  exact H.1

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_er_star_variation