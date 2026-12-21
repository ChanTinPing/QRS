module

public import BookSingleSurvivalFixedCodeMass
public import RemovalTerminalLawEarlyTrackingSpread
@[expose] public section

/-! # Multiplying one fixed witness's conditional clock cost by
the genuine uniform-live-triangle prefix survival bound -/
namespace JSP960.BookSingleSurvival.AnnealFixed
open JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.RemovalTerminalLaw
open WitnessMass AnnealedBudget OffPathEnvelope
open scoped BigOperators
noncomputable section
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- A terminal query score may be evaluated on the genuine prefix
transition tree, while requiring one fixed support on the whole path. -/
def guardedQueryMass (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (last : Graph → ℝ) : ℕ → ℕ → Graph → ℝ
  | 0,i,g => if good i g ∧ (∀ e ∈ F, e ∈ g) then last g else 0
  | n+1,i,g => if good i g ∧ (∀ e ∈ F, e ∈ g) then
      (∑ u ∈ liveProposals T g, guardedQueryMass T F good last n (i+1) (removeOffer g u)) /
        (liveProposals T g).card else 0

theorem guarded_query_le_survival (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (last : Graph → ℝ) (B : ℝ)
    (hLast : ∀ i G, good i G → (∀ e ∈ F, e ∈ G) → last G ≤ B)
    (steps i : ℕ) (g : Graph) :
    guardedQueryMass T F good last steps i g ≤ B * guardedSeedSurvival T F good steps i g := by
  induction steps generalizing i g with
  | zero =>
    by_cases h : good i g ∧ (∀ e ∈ F, e ∈ g)
    · simp only [guardedQueryMass,guardedSeedSurvival,ite_eq_left h,mul_one]
      exact hLast i g h.1 h.2
    · simp only [guardedQueryMass,guardedSeedSurvival,ite_eq_right h,mul_zero,le_refl]
  | succ j ih =>
    by_cases h : good i g ∧ (∀ e ∈ F, e ∈ g)
    · simp only [guardedQueryMass,guardedSeedSurvival,ite_eq_left h]
      rw [← mul_div_assoc,Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun u _ => ih (i+1) (removeOffer g u)
    · simp only [guardedQueryMass,guardedSeedSurvival,ite_eq_right h,mul_zero,le_refl]

theorem guarded_query_actual_spread (T : Finset Offer) (F : Finset Edge)
    (good : ℕ → Graph → Prop) (g : Graph) (m₀ ε : ℝ) (n : ℕ)
    (hm : 0 < m₀-3*(n:ℝ)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      ∃ Y δ : ℝ, 0 < Y ∧ 0 ≤ δ ∧
        (∀ e ∈ G, (1-δ)*Y ≤ ((trackingWedges T G e).card:ℝ) ∧
          ((trackingWedges T G e).card:ℝ) ≤ (1+δ)*Y) ∧
        2*δ*(F.card:ℝ)*Y+(F.card.choose 2:ℝ) ≤ ε*(F.card:ℝ)*Y)
    (score : Graph → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ i G, good i G → (∀ e ∈ F, e ∈ G) → score G ≤ B) :
    let p := (m₀-3*(n:ℝ))/m₀
    guardedQueryMass T F good score n 0 g ≤ B * p ^ F.card *
      Real.exp ((F.card:ℝ)* (ε*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
        3/(m₀-3*(n:ℝ)))) := by
  intro p
  have h := guarded_query_le_survival T F good score B hs n 0 g
  have ha := guarded_seed_spread_upper T F good g m₀ ε n hm hε hε' hgood
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ha hB)

/-- The finite code alphabet and the same short-witness factorials
from actual conditional clock integration combine into the
length-bin scale. Per-code mass already includes the fixed support
guard and the exp(spread error), represented here by a common S. -/
theorem one_shape_bin
    {I : Type*} (codes : Finset I) (mass : I → ℝ)
    (n p D S : ℝ) (hp : 0 ≤ p) (hD : 0 < D) (hS : 0 ≤ S)
    (hd : D = n*p^2) (m v a b c : ℕ)
    (hCount : (codes.card:ℝ) ≤ 16*(2*n)^(a+b+c)*((v:ℝ)+(a+b+c:ℕ))*((a+b+c:ℕ):ℝ))
    (hMass : ∀ i ∈ codes,
      mass i ≤ S * p^(2*m+2*(a+b+c)+1) *
        ((scale D)^3*(2*timeBudget D)^(a+b+c)) /
        ((3:ℝ)/4)^2 / ((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ))) :
    let j := a+b+c
    ∑ i ∈ codes, mass i ≤
      ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (scale D)^3 *
        ((v:ℝ)+(j:ℝ)) * (j:ℝ) *
        coeff (4*D*timeBudget D) a * coeff (4*D*timeBudget D) b * coeff (4*D*timeBudget D) c := by
  intro j
  let bnd := S * p^(2*m+2*j+1) * ((scale D)^3*(2*timeBudget D)^j) /
        ((3:ℝ)/4)^2 / ((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ))
  have hT := timeBudget_nonneg hD
  have hSc := scale_pos hD.le
  have hB : 0 ≤ bnd := by unfold bnd; positivity
  have hS0 : ∑ i ∈ codes, mass i ≤ (codes.card:ℝ)*bnd := by
    calc
      _ ≤ ∑ i ∈ codes, bnd := Finset.sum_le_sum hMass
      _ = _ := by simp
  have hS1 := hS0.trans (mul_le_mul_of_nonneg_right hCount hB)
  apply hS1.trans
  apply le_of_eq

  unfold bnd coeff
  have hh : p^(2*m+2*j+1) = p^(2*m+1)*(p^2)^j := by
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  have hx : (2*n)^j * (p^2)^j * (2*timeBudget D)^j = (4*D*timeBudget D)^j := by
    rw [← mul_pow,← mul_pow,hd]
    congr 1
    ring
  rw [hh]
  -- Explicit regrouping keeps the product of three factorials.
  simp only [div_eq_mul_inv,mul_inv_rev]
  let P := (16:ℝ) * (((3:ℝ)/4)^2)⁻¹ * S * p^(2*m+1) * (scale D)^3 *
    ((v:ℝ)+(j:ℝ)) * (j:ℝ) * ((a.factorial:ℝ)⁻¹*(b.factorial:ℝ)⁻¹*(c.factorial:ℝ)⁻¹)
  calc
    _ = P * ((2*n)^j * (p^2)^j * (2*timeBudget D)^j) := by dsimp [P,j]; ring
    _ = _ := by rw [hx]; dsimp [P,j]; rw [pow_add,pow_add]; ring

/-- Summation over all short lengths gives an explicit polynomial in
the handoff codegree scale. No growth-length or vertex-alphabet loss
remains in the short-bin answer. -/
theorem short_bins_sum (A B C : Finset Nat) (mass : Nat → Nat → Nat → ℝ)
    (p D S : ℝ) (hp : 0 ≤ p) (hD : 0 < D) (hS : 0 ≤ S) (m v : ℕ) (hv : v ≤ 4)
    (hMass : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      let j := a+b+c
      mass a b c ≤
        ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (scale D)^3 *
          ((v:ℝ)+(j:ℝ)) * (j:ℝ) *
          coeff (4*D*timeBudget D) a * coeff (4*D*timeBudget D) b * coeff (4*D*timeBudget D) c) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, mass a b c ≤
      ((64:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (scale D)^27 := by
  let x := 4*D*timeBudget D
  let D₀ := ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(2*m+1) * (scale D)^3
  have hSc := scale_pos hD.le
  have hT := timeBudget_nonneg hD
  have hx : 0 ≤ x := by unfold x; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hv' : (v:ℝ) ≤ 4 := by exact_mod_cast hv
  have hSum := three_chain_sum_le_exp A B C hx 2
  rw [show Real.exp (3*((2:ℝ)^2*x)) = (scale D)^24 by
    rw [show 3*((2:ℝ)^2*x) = (24:ℝ)*(2*D*timeBudget D) by dsimp [x]; ring]
    simpa [scale] using time_budget_exp_pow D hD 24] at hSum
  have hpt (a b c : ℕ) :
      ((v:ℝ)+((a+b+c:ℕ):ℝ))*((a+b+c:ℕ):ℝ) ≤ 4*((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 := by
    let j : ℝ := ((a+b+c:ℕ):ℝ)
    have hj : 0 ≤ j := by positivity
    have hpoly : (v:ℝ)*j ≤ 4*j := mul_le_mul_of_nonneg_right hv' hj
    have hj2 : 0 ≤ j^2 := sq_nonneg _
    change ((v:ℝ)+j)*j ≤ _
    rw [show (a:ℝ)+(b:ℝ)+(c:ℝ) = j by simp [j]]
    nlinarith only [hpoly,hj,hj2]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        (4*D₀) * ((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 * coeff x a * coeff x b * coeff x c := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro c hc
      refine (hMass a ha b hb c hc).trans ?_
      change D₀*((v:ℝ)+((a+b+c:ℕ):ℝ))*((a+b+c:ℕ):ℝ)*coeff x a*coeff x b*coeff x c ≤ _
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpt a b c) hD₀) (coeff_nonneg hx a))
          (coeff_nonneg hx b)) (coeff_nonneg hx c)
      convert hh using 1 <;> ring
    _ = (4*D₀)*(∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        ((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 * coeff x a * coeff x b * coeff x c) := by
      simp only [← mul_assoc,Finset.mul_sum]
    _ ≤ (4*D₀)*(scale D)^24 := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by
      dsimp [D₀]
      rw [show (27:ℕ) = 3+24 by norm_num,pow_add]
      ring

end
end JSP960.BookSingleSurvival.AnnealFixed

