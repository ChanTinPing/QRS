module

public import Response.ER.Schur
@[expose] public section
open Matrix Finset Real Set
noncomputable section
namespace Response.ER

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def dotMean (w : Ω → ℝ) (f : Ω → ι → ℝ) :=
  Matrix.of (fun i j => ∑ u, w u * (f u i * f u j))

theorem dotMean_psd {w : Ω → ℝ} (hw : ∀ u, 0 ≤ w u) (f : Ω → ι → ℝ) :
    (dotMean w f).PosSemidef := by
  classical
  have h (s : Finset Ω) : (Matrix.of (fun i j => ∑ u ∈ s, w u * (f u i * f u j))).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact PosSemidef.zero
    | @insert u s hu ih =>
      have he := ((posSemidef_vecMulVec_self_star (f u)).smul (hw u)).add ih
      convert he using 1
      ext i j
      simp [sum_insert hu,vecMulVec]
  exact h univ

def pairTest (A : Matrix ι ι ℝ) (p q : ι → ℝ) :=
  ∑ i, p i * ∑ j, q j * A i j

theorem pair_symm {A : Matrix ι ι ℝ} (h : ∀ i j, A i j = A j i) (p q : ι → ℝ) :
    pairTest A p q = pairTest A q p := by
  unfold pairTest
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h j i]
  ring

theorem dyadic_comparison {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hb : ∀ i j, A i j ∈ Icc (0:ℝ) 1) (n : ℕ)
    (p q : ι → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    let B := Matrix.of (fun i j => (1-A i j)^(alpha n))
    pairTest B p p + pairTest B q q ≤ 2*pairTest B p q := by
  let M := Matrix.of (fun i j => 1-(1-A i j)^(alpha n))
  let B := Matrix.of (fun i j => (1-A i j)^(alpha n))
  have hM : M.PosSemidef := power_psd ha hb n
  have hS (i j : ι) : M i j = M j i := by simpa using (hM.isHermitian.apply i j).symm
  have h : 0 ≤ pairTest M (p-q) (p-q) := by
    simpa [dotProduct,mulVec,pairTest,mul_comm] using hM.dotProduct_mulVec_nonneg (p-q)
  have hsub (a b c : ι → ℝ) : pairTest M (a-b) c = pairTest M a c - pairTest M b c := by
    simp only [pairTest,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hsub,pair_symm hS p (p-q),pair_symm hS q (p-q),hsub,hsub,pair_symm hS q p] at h
  have hc (a b : ι → ℝ) (h₁ : ∑ i, a i = 1) (h₂ : ∑ i, b i = 1) :
      pairTest M a b = 1 - pairTest B a b := by
    simp only [pairTest,M,B,Matrix.of_apply,mul_sub,mul_one,sum_sub_distrib,h₁,h₂]
  rw [hc p p hp hp,hc p q hp hq,hc q q hq hq] at h
  change pairTest B p p + pairTest B q q ≤ 2*pairTest B p q
  linarith
end Response.ER
