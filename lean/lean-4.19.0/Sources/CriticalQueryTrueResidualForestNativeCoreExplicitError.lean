module

public import CriticalQueryTrueResidualForestNativeJansonNumeric
public import CriticalQueryTrueResidualForestNativeJansonHole
public import CriticalQueryTrueResidualForestNativeCoreNormalizedAbsence
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem forest_core_diagonal_exponent_bound (S : Finset (Finset V))
    (q K : ℝ) (hq : 0≤q) (hq1 : q≤1/2) (hmin : ∀ F∈S,3≤F.card)
    (hK : ∑ F∈S,(F.card:ℝ)^2*q^F.card ≤ K) :
    (∑ F∈S,(q^F.card)^2/(1-q^F.card))≤2*q^3*K := by
  have h (F : Finset V) (hF : F∈S) :
      (q^F.card)^2/(1-q^F.card) ≤ (2*q^3)*((F.card:ℝ)^2*q^F.card) := by
    have hp : q^F.card≤q^3 := pow_le_pow_of_le_one hq (by linarith) (hmin F hF)
    have hp₁ : q^F.card≤1/2 := hp.trans
      ((pow_le_pow_of_le_one hq (by linarith) (show 1≤3 by omega)).trans_eq (pow_one q) |>.trans hq1)
    have hc : 1≤(F.card:ℝ)^2 := by
      have h : (3:ℝ)≤F.card := by exact_mod_cast hmin F hF
      nlinarith only [h,sq_nonneg ((F.card:ℝ)-1)]
    have hP : 0≤q^F.card := by positivity
    calc
      (q^F.card)^2/(1-q^F.card) ≤ 2*(q^F.card)^2 := by
        apply (div_le_iff₀ (by linarith only [hp₁])).mpr
        have H := mul_nonneg (show 0≤1-2*q^F.card by linarith only [hp₁]) (sq_nonneg (q^F.card))
        nlinarith only [H]
      _ ≤ (2*q^3)*q^F.card := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hP]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hP
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem forest_true_hole_core_explicit_error (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (K : Finset ℕ) (M : ℕ)
    (q lam B C Λ : ℝ) (φ : H→ℝ) (hq : 0<q) (hq1 : q≤1/2) (hLam : 0<lam)
    (hB : 0≤B) (hC : 0≤C) (hν : q*lam<1) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x : H,(∑ y : H,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hM : ∀ l∈K,l≤M)
    (hCo : ∀ x y : V,x≠y→ residualRawTwoWalks G x y≤B)
    (h3 : ∀ x y,forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 3 x≤C)
    (hSmall : 2*(M:ℝ)^2*(q*B+(16*C/(q*lam^3))/(1-q*lam))≤1/2)
    (hΛ : ∑ F∈forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K,
       (F.card:ℝ)^2*q^F.card≤Λ) :
    let Q := forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K
    let μ := ∑ F∈Q,q^F.card
    let A := q*B+(16*C/(q*lam^3))/(1-q*lam)
    let P := eventProb (bitField q hq.le (by linarith)) (avoids (fun F=>allPresent F) Q)
    Real.exp (-μ-2*q^3*Λ)≤P ∧ P≤Real.exp (-μ+8*A*Λ) := by
  classical
  dsimp only
  let Q := forestCoreCatalogLengths (G.comap (Subtype.val : H→V)) K
  let A := q*B+(16*C/(q*lam^3))/(1-q*lam)
  have hQ (F : Finset H) (hF : F∈Q) :
      F.card∈K ∧ forestChordlessCycleSupport (G.comap Subtype.val) F := (mem_filter.mp hF).2
  have hmin (F : Finset H) (hF : F∈Q) : 3≤F.card := by
    obtain ⟨m,hm,e,_,_,he⟩ := (hQ F hF).2
    rw [←he,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    exact hm
  have hn : 0<1-q*lam := sub_pos.mpr hν
  have hA : 0≤A := by dsimp [A]; positivity
  have hA' (F : Finset H) (hF : F∈Q) : 2*(F.card:ℝ)^2*A≤1/2 := by
    have hc : (F.card:ℝ)≤M := by exact_mod_cast hM _ (hQ F hF).1
    have hp : (F.card:ℝ)^2 ≤ M^2 := pow_le_pow_left₀ (by positivity) hc _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hA).trans hSmall
  have hP := forest_true_hole_core_poisson_absence G H Q M q lam B C φ hq (by linarith) hLam
    hB hC hν hφ hev (fun F hF=>(hQ F hF).2) (fun F hF=>hM _ (hQ F hF).1) hCo h3
    (fun F hF=>lt_of_le_of_lt (hA' F hF) (by norm_num))
  have hV := forest_core_diagonal_exponent_bound Q q Λ hq.le hq1 hmin hΛ
  have hJ := forest_core_overlap_exponent_bound Q q A Λ hq.le hq1 hA
    (fun F hF=>by have := hmin F hF; omega) hA' hΛ
  exact ⟨(Real.exp_le_exp.mpr (sub_le_sub_left hV _)).trans hP.1,
    hP.2.trans (Real.exp_le_exp.mpr (add_le_add_right hJ _))⟩

#print axioms forest_core_diagonal_exponent_bound
#print axioms forest_true_hole_core_explicit_error
end
end JSP960.CriticalQuery.FixedSample
