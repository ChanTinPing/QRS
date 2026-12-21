module

public import BookSingleSurvivalPrefixExpectation
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival JSP960.BookJointSurvival
open PrefixExpectation AnnealFixed WitnessMass AnnealedBudget OffPathEnvelope
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
theorem t4_one_shape_bin
    {I : Type*} (codes : Finset I) (mass : I → ℝ)
    (n p D S : ℝ) (hp : 0 ≤ p) (hD : 0 < D) (hS : 0 ≤ S)
    (hd : D = n*p^2) (m v a b c : ℕ)
    (hCount : (codes.card:ℝ) ≤ 16*(2*n)^(a+b+c)*((v:ℝ)+(a+b+c:ℕ))*((a+b+c:ℕ):ℝ))
    (hMass : ∀ i ∈ codes,
      mass i ≤ S * p^(m+2*(a+b+c)+1) *
        ((scale D)^3*(2*timeBudget D)^(a+b+c)) /
        ((3:ℝ)/4)^2 / ((a.factorial:ℝ)*(b.factorial:ℝ)*(c.factorial:ℝ))) :
    let j := a+b+c
    ∑ i ∈ codes, mass i ≤
      ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(m+1) * (scale D)^3 *
        ((v:ℝ)+(j:ℝ)) * (j:ℝ) *
        coeff (4*D*timeBudget D) a * coeff (4*D*timeBudget D) b * coeff (4*D*timeBudget D) c := by
  intro j
  let bnd := S * p^(m+2*j+1) * ((scale D)^3*(2*timeBudget D)^j) /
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
  change _ * bnd = _
  unfold bnd coeff
  have hh : p^(m+2*j+1) = p^(m+1)*(p^2)^j := by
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
  let P := (16:ℝ) * (((3:ℝ)/4)^2)⁻¹ * S * p^(m+1) * (scale D)^3 *
    ((v:ℝ)+(j:ℝ)) * (j:ℝ) * ((a.factorial:ℝ)⁻¹*(b.factorial:ℝ)⁻¹*(c.factorial:ℝ)⁻¹)
  calc
    _ = P * ((2*n)^j * (p^2)^j * (2*timeBudget D)^j) := by dsimp [P,j]; ring
    _ = _ := by rw [hx]; dsimp [P,j]; rw [pow_add,pow_add]; ring

theorem t4_short_bins_sum (A B C : Finset Nat) (mass : Nat → Nat → Nat → ℝ)
    (p D S : ℝ) (hp : 0 ≤ p) (hD : 0 < D) (hS : 0 ≤ S) (m v : ℕ)
    (hMass : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      let j := a+b+c
      mass a b c ≤
        ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(m+1) * (scale D)^3 *
          ((v:ℝ)+(j:ℝ)) * (j:ℝ) *
          coeff (4*D*timeBudget D) a * coeff (4*D*timeBudget D) b * coeff (4*D*timeBudget D) c) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, mass a b c ≤
      (((16:ℝ)*((v:ℝ)+4))/((3:ℝ)/4)^2) * S * p^(m+1) * (scale D)^27 := by
  let x := 4*D*timeBudget D
  let D₀ := ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(m+1) * (scale D)^3
  have hSc := scale_pos hD.le
  have hT := timeBudget_nonneg hD
  have hx : 0 ≤ x := by unfold x; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hSum := three_chain_sum_le_exp A B C hx 2
  rw [show Real.exp (3*((2:ℝ)^2*x)) = (scale D)^24 by
    rw [show 3*((2:ℝ)^2*x) = (24:ℝ)*(2*D*timeBudget D) by dsimp [x]; ring]
    simpa [scale] using time_budget_exp_pow D hD 24] at hSum
  have hpt (a b c : ℕ) :
      ((v:ℝ)+((a+b+c:ℕ):ℝ))*((a+b+c:ℕ):ℝ) ≤ ((v:ℝ)+4)*((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 := by
    let j : ℝ := ((a+b+c:ℕ):ℝ)
    have hj : 0 ≤ j := by positivity
    have hv' : 0 ≤ (v:ℝ) := by positivity
    have hj2 : 0 ≤ j^2 := sq_nonneg _
    change ((v:ℝ)+j)*j ≤ _
    rw [show (a:ℝ)+(b:ℝ)+(c:ℝ) = j by simp [j]]
    nlinarith only [hj,hv',hj2, mul_nonneg hv' hj,mul_nonneg hv' hj2]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        (((v:ℝ)+4)*D₀) * ((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 * coeff x a * coeff x b * coeff x c := by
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
    _ = (((v:ℝ)+4)*D₀)*(∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        ((a:ℝ)+(b:ℝ)+(c:ℝ)+1)^2 * coeff x a * coeff x b * coeff x c) := by
      simp only [← mul_assoc,Finset.mul_sum]
    _ ≤ (((v:ℝ)+4)*D₀)*(scale D)^24 := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by
      dsimp [D₀]
      rw [show (27:ℕ) = 3+24 by norm_num,pow_add]
      ring

theorem t4_prefix_all_short_codes
    (v₀ n d : ℕ)
    (physical : Fin 4 → Finset Edge) (seed : Finset Edge) (labels : Fin v₀ → Nat)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (D p S : ℝ) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S)
    (hDcal : D = (n:ℝ)*p^2)
    (hSpread : ∀ F : Finset Edge, F.card ≤ seed.card+6*d+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H =>
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        ∑ code : CodeEvent.Code n v₀ a.1 b.1 c.1,
          if PairScore.isLive code physical seed labels H
          then PairScore.clockCoef D a.1 b.1 c.1 else 0) steps i g ≤
      (((16:ℝ)*((v₀:ℝ)+4))/((3:ℝ)/4)^2) * S * p^(seed.card+1) * (OffPathEnvelope.scale D)^27 := by
  classical
  let codeMass (a b c : ℕ) (code : CodeEvent.Code n v₀ a b c) :=
    prefixValue T good (fun H => if PairScore.isLive code physical seed labels H
        then PairScore.clockCoef D a b c else 0) steps i g
  let bins (a b c : ℕ) := ∑ code : CodeEvent.Code n v₀ a b c, codeMass a b c code
  have hBnd (a : ℕ) (ha : a < d) (b : ℕ) (hb : b < d) (c : ℕ) (hc : c < d) :
      let j := a+b+c
      bins a b c ≤ ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(seed.card+1) * (OffPathEnvelope.scale D)^3 *
        ((v₀:ℝ)+(j:ℝ)) * (j:ℝ) *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) a *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) b *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) c := by
    have hCount :
        ((Finset.univ : Finset (CodeEvent.Code n v₀ a b c)).card:ℝ) ≤
          16*(2*(n:ℝ))^(a+b+c)*((v₀:ℝ)+(a+b+c:ℕ))*((a+b+c:ℕ):ℝ) := by
      rw [Finset.card_univ,EncodedBudget.enlarged_encoding_count n v₀ a b c]
      norm_cast
      simp only [Nat.add_assoc, le_refl]
    apply t4_one_shape_bin _ _ _ p D S hp hD hS hDcal seed.card v₀ a b c hCount
    intro code _
    have hh := prefix_fixed_code_score code physical seed labels T good steps i g D p S hD hp hS
      (fun F hF => hSpread F (by rw [hF]; omega))
    change codeMass a b c code ≤ _
    unfold PairScore.clockCoef at hh
    convert hh using 1
    ring
  have hEach : ∀ a ∈ Finset.range d, ∀ b ∈ Finset.range d, ∀ c ∈ Finset.range d,
      let j := a+b+c
      bins a b c ≤ ((16:ℝ)/((3:ℝ)/4)^2) * S * p^(seed.card+1) * (OffPathEnvelope.scale D)^3 *
        ((v₀:ℝ)+(j:ℝ)) * (j:ℝ) *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) a *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) b *
          WitnessMass.coeff (4*D*WitnessMass.timeBudget D) c :=
    fun a ha b hb c hc => hBnd a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) c (Finset.mem_range.mp hc)
  calc
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, bins a.1 b.1 c.1 := by
      simp only [prefix_sum,bins,codeMass]
    _ = ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d, ∑ c ∈ Finset.range d, bins a b c := by
      rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ∑ b : Fin d, ∑ c : Fin d, bins a b.1 c.1) d]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => ∑ c : Fin d, bins a b c.1) d]
      apply Finset.sum_congr rfl
      intro b hb
      exact Fin.sum_univ_eq_sum_range (bins a b) d
    _ ≤ _ := t4_short_bins_sum _ _ _ bins p D S hp hD hS seed.card v₀ hEach

theorem t4_prefix_pair_risk
    (v₀ n d : ℕ) (physical : Fin 4 → Finset Edge)
    (seed : Finset Edge) (labels : Fin v₀ → Nat) (U : Finset Nat)
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (D p S qLong : ℝ) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S) (hQ : 0 ≤ qLong)
    (hDcal : D = (n:ℝ)*p^2)
    (hSpread : ∀ F : Finset Edge, F.card ≤ seed.card+6*d+1 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H =>
      pay seed qLong H +
      (if seed ⊆ H.toFinset ∧ PairScore.seedExtra H seed U then 1 else 0) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        ∑ code : CodeEvent.Code n v₀ a.1 b.1 c.1,
          if PairScore.isLive code physical seed labels H
          then PairScore.clockCoef D a.1 b.1 c.1 else 0))
      steps i g ≤
    qLong*S*p^seed.card + S*p^(seed.card+1)*
      ((U.card:ℝ)^2 + (((16:ℝ)*((v₀:ℝ)+4))/((3:ℝ)/4)^2)*(scale D)^27) := by
  classical
  rw [prefix_add,prefix_add,prefix_pay]
  have hE := prefix_seed_extra_score seed U T good steps i g p S hp hS
    (fun F hF => hSpread F (by rw [hF]; omega))
  have hC := t4_prefix_all_short_codes v₀ n d physical seed labels T good steps i g D p S hD hp hS hDcal hSpread
  have hL := mul_le_mul_of_nonneg_left (hSpread seed (by omega)) hQ
  refine (add_le_add (add_le_add hL hE) hC).trans_eq ?_
  ring

end
end JSP960.BookPrivateCavity.SameM

