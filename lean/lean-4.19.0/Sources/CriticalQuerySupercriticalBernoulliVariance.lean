module

public import CriticalQueryOrderedIidCountTail
@[expose] public section

/-! Bernoulli-weighted bounded differences in exact finite paths.
This is the conditional-variance proof of the Efron–Stein bound needed
for fixed-depth local filters. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

def nativeIndependentBoolLipschitz : (n : ℕ)→(Path Bool n→ℝ)→ℝ→Prop
  | 0, _, _ => True
  | n+1, f, B =>
    (∀ w : Path Bool n, |f (true,w)-f (false,w)|≤B) ∧
      nativeIndependentBoolLipschitz n (fun w=>f (false,w)) B ∧
      nativeIndependentBoolLipschitz n (fun w=>f (true,w)) B

def nativeFiniteLawVariance {A : Type*} [Fintype A] (P : FiniteLaw A) (f : A→ℝ) : ℝ :=
  pathMean P (fun w=>f w^2)-(pathMean P f)^2

theorem native_independent_bool_variance_bound
    (p : ℝ) (hp : 0≤p) (h1 : p≤1) (B : ℝ) (_hB : 0≤B)
    (n : ℕ) (f : Path Bool n→ℝ) (hf : nativeIndependentBoolLipschitz n f B) :
    nativeFiniteLawVariance (iid p hp h1 n) f≤(n:ℝ)*p*(1-p)*B^2 := by
  induction n with
  | zero =>
    have hU : (univ : Finset (Path Bool 0))={PUnit.unit} := by
      ext w
      change PUnit at w
      cases w
      simp
    simp [nativeFiniteLawVariance,pathMean,iid,pathLaw,nilLaw,hU]
  | succ n ih =>
    obtain ⟨hFront,hL,hR⟩ := hf
    let P := iid p hp h1 n
    let f₀ := fun w : Path Bool n=>f (false,w)
    let f₁ := fun w : Path Bool n=>f (true,w)
    let μ₀ := pathMean P f₀
    let μ₁ := pathMean P f₁
    have he (h : Path Bool (n+1)→ℝ) :
        pathMean (iid p hp h1 (n+1)) h =
          (1-p)*pathMean P (fun w=>h (false,w))+p*pathMean P (fun w=>h (true,w)) := by
      rw [iid_succ,pathMean_join_exact,Fintype.sum_bool]
      simp only [bern,Bool.false_eq_true,if_false,if_true,P]
      ring
    have hMean : |μ₁-μ₀|≤B := by
      have hM : μ₁-μ₀=∑ w,P.mass w*(f₁ w-f₀ w) := by
        unfold μ₁ μ₀ pathMean
        rw [←sum_sub_distrib]
        apply sum_congr rfl
        intro w _
        ring
      rw [hM]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul,abs_of_nonneg (P.nonneg _)]
      calc
        _ ≤ ∑ w,P.mass w*B :=
          sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (hFront w) (P.nonneg w))
        _ = B := by rw [←sum_mul,P.total,one_mul]
    have hSq : (μ₁-μ₀)^2≤B^2 := by
      rw [←sq_abs (μ₁-μ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hMean 2
    have hVar : nativeFiniteLawVariance (iid p hp h1 (n+1)) f=
        (1-p)*nativeFiniteLawVariance P f₀+p*nativeFiniteLawVariance P f₁+
          p*(1-p)*(μ₁-μ₀)^2 := by
      unfold nativeFiniteLawVariance
      rw [he,he]
      change (1-p)*pathMean P (fun w=>f₀ w^2)+p*pathMean P (fun w=>f₁ w^2)-
        ((1-p)*μ₀+p*μ₁)^2=
        (1-p)*(pathMean P (fun w=>f₀ w^2)-μ₀^2)+
        p*(pathMean P (fun w=>f₁ w^2)-μ₁^2)+p*(1-p)*(μ₁-μ₀)^2
      ring
    rw [hVar,Nat.cast_succ]
    have hA := mul_le_mul_of_nonneg_left (ih f₀ hL) (sub_nonneg.mpr h1)
    have hC := mul_le_mul_of_nonneg_left (ih f₁ hR) hp
    have hD := mul_le_mul_of_nonneg_left hSq (mul_nonneg hp (sub_nonneg.mpr h1))
    linarith only [hA,hC,hD]

#print axioms native_independent_bool_variance_bound
end
end JSP960.CriticalQuery.FixedSample

