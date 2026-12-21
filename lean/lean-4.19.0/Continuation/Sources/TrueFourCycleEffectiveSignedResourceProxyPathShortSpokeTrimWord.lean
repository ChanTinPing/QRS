module

public import TrueFourCycleEffectiveRelativePortProductCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Count ordinary tails by *occurrences* at their respective clock
times. Each ordinary move has two factors; the five extra factors
are the two endpoint tails, the passive tail and the two central
rims. The common spoke's covariance is outside the positive product.
Its possibly vanishing deficit is never divided. -/
theorem effective_proxy_short_spoke_trim_word {p q : ℕ}
    (a b : (((Fin p⊕Fin q)×Bool)⊕Fin 5)→ℝ)
    {δ x y x' y' : ℝ} (hδ : 0≤δ) (h2 : (1+δ)^(2*(p+q)+5)≤2)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (h : ∀ i,|a i-b i|≤δ*b i)
    (hx : 0≤x) (hx' : 0≤x') (hy' : 0≤y') (hy₁ : y'≤1) (hyU : y≤1)
    (hX : |x'-x|≤δ*x) (hY : |y'-y|≤δ*y) :
    |(∏ i,a i)*(x'*(1-y'))-(∏ i,b i)*(x*(1-y))|≤
      (2*((2*(p+q)+5:ℕ):ℝ)*δ*(1+δ)+2*δ)*x*(∏ i,b i) := by
  let s : Finset (((Fin p⊕Fin q)×Bool)⊕Fin 5) := univ
  have hS : s.card=2*(p+q)+5 := by simp [s,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
  have H := effective_port_trim_shared_center_word s a b hδ (hS.symm ▸ h2)
    (fun i _=>ha i) (fun i _=>hb i) (fun i _=>h i)
    hx hx' hy' hy₁ hyU hX hY
  simpa only [s,hS] using H

#print axioms effective_proxy_short_spoke_trim_word
end
end JSP960.TrueFourCycle
