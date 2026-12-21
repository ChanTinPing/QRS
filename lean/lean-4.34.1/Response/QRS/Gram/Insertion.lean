module

public import Response.QRS.Gram.Anchor
@[expose] public section

/-!
# Acting on the actual posteriors

Input and output alphabets may differ. A fixed nonnegative insertion M
updates prior and posterior vectors by normalization after applying M.
Within each prior fibre the record weights change by the relative
retained mass. No weighting is applied to the distribution of priors.
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Matrix Real
variable {X ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
variable {A B : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ} {r : ℝ}

def retained (M : Matrix J I ℝ) (p : I → ℝ) := ∑ j, (M *ᵥ p) j

def update (M : Matrix J I ℝ) (p : I → ℝ) :=
  (retained M p)⁻¹ • (M *ᵥ p)

def likelihoodCost (A : Matrix I I ℝ) (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ)
    (i j : ι) := entropy (form A (p i) (p j) / form A (x (g i)) (x (g j)))

theorem pull_form (pull : Mᵀ * C * M = r • B) (p q : I → ℝ) :
    form C (M *ᵥ p) (M *ᵥ q) = r * form B p q := by
  have h : p ᵥ* Mᵀ = M *ᵥ p := by rw [← Matrix.mulVec_transpose,transpose_transpose]
  unfold form
  rw [← h,← Matrix.dotProduct_mulVec, mulVec_mulVec,mulVec_mulVec,
    pull,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem normalized_form (pull : Mᵀ * C * M = r • B) (p q : I → ℝ) :
    form C (update M p) (update M q) = r * form B p q / (retained M p * retained M q) := by
  rw [update,update,form,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    ← pull_form pull p q,form,div_eq_mul_inv,mul_inv]
  ring

omit [Fintype ι] in
theorem normalized_cost (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) :
    likelihoodCost C g (update M ∘ p) (update M ∘ x) =
      selectedCost B g p x (fun i => retained M (p i) / retained M (x (g i))) := by
  funext i j
  simp only [likelihoodCost,Function.comp_apply,normalized_form pull,selectedCost]
  rw [div_div_div_comm,mul_div_mul_left _ _ hr.ne',div_mul_div_comm]

theorem killed {q : I → ℝ} (m : ∀ j k, 0 ≤ M j k) (hq : ∀ k, 0 ≤ q k)
    (hz : retained M q = 0) : M *ᵥ q = 0 := by
  have h (j : J) (_ : j ∈ univ) : 0 ≤ (M *ᵥ q) j :=
    sum_nonneg fun k _ => mul_nonneg (m j k) (hq k)
  exact funext fun j => (sum_eq_zero_iff_of_nonneg h).mp hz j (mem_univ j)

/-- For the raw test there is no change to the coefficients. -/
theorem raw_response (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (e : I → ℝ) (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef) (p : ι → I → ℝ)
    (hs : ∀ i, 0 < form B (p i) e)
    (hp : ∀ i, 0 < form A (p i) (p i)) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  obtain ⟨n,U,hu⟩ := anchor_bank out
  have hb : ChartFor B (B *ᵥ e) U := hu
  have hbp (i : ι) : 0 < form B (p i) (p i) := by
    have h := loss.dotProduct_mulVec_nonneg (p i)
    rw [star_trivial,sub_mulVec,dotProduct_sub] at h
    exact (hp i).trans_le (sub_nonneg.mp h)
  have hpos (i j : ι) : 0 < form B (p i) (p j) := by
    rw [hb.rep (hbp i).le (hbp j).le]
    exact mul_pos (mul_pos (hs i) (hs j)) (sub_pos.mpr
      (abs_lt.mp (dot_abs (hb.interior (hbp i)) (hb.interior (hbp j)))).2)
  have eq (i j : ι) : logCost (form C) (M *ᵥ p i) (M *ᵥ p j) =
      logCost (form B) (p i) (p j) - log r := by
    rw [logCost,pull_form pull,log_mul hr.ne' (hpos i j).ne',logCost]
    ring
  apply le_trans _ (psd_log out loss p hp hs hc)
  exact le_of_eq (by simp only [energy,cross,eq,mul_sub,sum_sub_distrib,←sum_mul,
    ←mul_sum,hc,mul_zero,zero_mul,sub_zero])

/-- The weights in the comparison are probabilities in each prior
fibre, with the normalized image prior as their common barycentre. -/
theorem response_balance (m : ∀ j k, 0 ≤ M j k)
    (p : ι → I → ℝ) (x : I → ℝ) (w : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (hw : ∀ i, 0 ≤ w i) (cal : ∀ k, ∑ i, w i * p i k = x k)
    (hx : 0 < retained M x) :
    let d := fun i => w i * (retained M (p i) / retained M x)
    (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 ∧ ∀ j, ∑ i, d i * update M (p i) j = update M x j := by
  have h (j : J) : ∑ i, w i * (M *ᵥ p i) j = (M *ᵥ x) j := by
    simp only [mulVec,dotProduct,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← cal k,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hn (i : ι) : 0 ≤ retained M (p i) := sum_nonneg fun j _ =>
    sum_nonneg fun k _ => mul_nonneg (m j k) (pp i k)
  refine ⟨fun i => mul_nonneg (hw i) (div_nonneg (hn i) hx.le),?_⟩
  constructor
  · simp only [← mul_div_assoc,← sum_div]
    unfold retained
    simp only [mul_sum]
    rw [sum_comm]
    simp only [h]
    exact div_self hx.ne'
  · intro j
    have h₀ (i : ι) : retained M (p i) * update M (p i) j = (M *ᵥ p i) j := by
      by_cases he : retained M (p i) = 0
      · rw [he,zero_mul,killed m (pp _) he]
        rfl
      rw [update,Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ he,one_mul]
    simp only [← mul_div_assoc,div_mul_eq_mul_div,mul_assoc,h₀,←sum_div,h]
    rw [update,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

/-- Direct comparison for the actual response, with selection performed
conditionally. For two calibrated channels c is their signed difference.
The hypotheses on A and B are tested on the input alphabet. -/
theorem response_energy (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (m : ∀ j k, 0 ≤ M j k) (e : I → ℝ)
    (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) (c : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (xx : ∀ y k, 0 ≤ x y k)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * p i k * F (g i) = 0)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y)) :
    let E := energy (likelihoodCost C g (update M ∘ p) (update M ∘ x))
      (fun i => c i * (retained M (p i) / retained M (x (g i)))) id
    0 ≤ E ∧ E ≤ energy (likelihoodCost A g p x) c id := by
  have hz {q : I → ℝ} (hq : ∀ k, 0 ≤ q k) (h : retained M q = 0) (z : I → ℝ) :
      form B q z = 0 := by
    have h₀ := pull_form pull q z
    rw [killed m hq h,form,zero_dotProduct] at h₀
    exact (mul_eq_zero.mp h₀.symm).resolve_left hr.ne'
  have hk (i : ι) (h : retained M (p i) / retained M (x (g i)) = 0) :
      p i ⬝ᵥ (B *ᵥ e) = 0 := by
    rcases div_eq_zero_iff.mp h with h | h
    · exact hz (pp i) h e
    have hh := loss.dotProduct_mulVec_nonneg (x (g i))
    rw [star_trivial,sub_mulVec,dotProduct_sub] at hh
    exact ((hx (g i)).trans_le (show form A (x (g i)) (x (g i)) ≤
      form B (x (g i)) (x (g i)) from sub_nonneg.mp hh)).ne'
        (hz (xx _) h _) |>.elim
  dsimp only
  rw [normalized_cost pull hr]
  have hm := selected_psd out loss g p x c _ cal hp hx hk
  have ident : selectedCost A g p x (fun _ => 1) = likelihoodCost A g p x := by
    funext i j
    simp only [selectedCost,mul_one,div_one,likelihoodCost]
  rw [ident] at hm
  exact hm

#print axioms raw_response
#print axioms response_balance
#print axioms normalized_cost
#print axioms response_energy

end Response.QRS.Gram
