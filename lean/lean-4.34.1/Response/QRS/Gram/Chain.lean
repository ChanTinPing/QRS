module

public import Mathlib.Algebra.Order.Star.Real
public import Response.QRS.Gram.Insertion
@[expose] public section

/-!
# A comparison along a chain of frozen insertions

The local order is closed under composition. Only the final pairing needs
a rank-one upper guard. Intermediate pairings need no separate sign,
diagonal, calibration, or spectral check. All record-domain hypotheses
are checked at the endpoints of the composite comparison.
-/

noncomputable section
namespace Response.QRS.Gram
open Matrix Real Finset
variable {I J K X ι : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype ι]
variable {A : Matrix I I ℝ} {B : Matrix J J ℝ} {C : Matrix K K ℝ}
variable {M : Matrix J I ℝ} {N : Matrix K J ℝ} {s : J → ℝ} {r t : ℝ}

/-- One local certificate in unnormalized units. -/
structure Step (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix J I ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  order : (Mᵀ * B * M - r • A).PosSemidef

/-- One geometric check on the final space only. -/
def Guard (B : Matrix J J ℝ) (s : J → ℝ) := (vecMulVec s s - B).PosSemidef

theorem Step.identity [DecidableEq I] (A : Matrix I I ℝ) : Step A A 1 1 := by
  exact ⟨zero_lt_one,by simpa using (PosSemidef.zero (n:=I) (R:=ℝ))⟩

-- Keep the original implicit section parameters of this public declaration.
set_option linter.unusedSectionVars false in
theorem Step.comp (h : Step A B M r) (k : Step B C N t) : Step A C (N*M) (t*r) := by
  refine ⟨mul_pos k.pos h.pos,?_⟩
  have hx := k.order.conjTranspose_mul_mul_same M
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul] at hx
  have hy := h.order.smul k.pos.le
  rw [smul_sub,smul_smul] at hy
  have hz := hx.add hy
  rw [sub_add_sub_cancel] at hz
  rw [transpose_mul]
  simpa only [Matrix.mul_assoc] using hz

namespace Step

def target (M : Matrix J I ℝ) (B : Matrix J J ℝ) (r : ℝ) :=
  r⁻¹ • (Mᵀ * B * M)

def back (M : Matrix J I ℝ) (s : J → ℝ) (r : ℝ) := (√r)⁻¹ • (Mᵀ *ᵥ s)

omit [Fintype I] in
theorem normalized (h : Step A B M r) :
    Mᵀ * B * M = r • target M B r := by
  rw [target,smul_smul,mul_inv_cancel₀ h.pos.ne',one_smul]

omit [Fintype I] in
theorem loss (h : Step A B M r) : (target M B r - A).PosSemidef := by
  have hz := h.order.smul (inv_pos.mpr h.pos).le
  rw [smul_sub,smul_smul,inv_mul_cancel₀ h.pos.ne',one_smul] at hz
  exact hz

-- Keep the original implicit section parameters of this public declaration.
set_option linter.unusedSectionVars false in
theorem guard (h : Step A B M r) (g : Guard B s) : Guard (target M B r) (back M s r) := by
  unfold Guard at g ⊢
  have hx := g.conjTranspose_mul_mul_same M
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
    mul_vecMulVec,vecMulVec_mul,←Matrix.mulVec_transpose] at hx
  unfold target back
  rw [smul_vecMulVec,vecMulVec_smul,smul_smul,←mul_inv,←sq,sq_sqrt h.pos.le,←smul_sub]
  exact hx.smul (inv_pos.mpr h.pos).le

theorem guard_input (h : Step A B M r) (g : Guard B s) : Guard A (back M s r) := by
  have hx := h.guard g
  unfold Guard at hx ⊢
  have hy := hx.add h.loss
  rwa [sub_add_sub_cancel] at hy

theorem back_apply (M : Matrix J I ℝ) (s : J → ℝ) (r : ℝ) (x : I → ℝ) :
    x ⬝ᵥ back M s r = (√r)⁻¹ * ((M *ᵥ x) ⬝ᵥ s) := by
  rw [back,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
    transpose_transpose]

/-- Orientation can be checked just once, on the final guard evaluated
on actual output columns. It need not be checked for any partial product. -/
theorem raw (h : Step A B M r) (g : Guard B s)
    (p : ι → I → ℝ) (hs : ∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s)
    (hp : ∀ i, 0 < form A (p i) (p i)) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost (form B)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  have out := h.guard g
  have hx (i : ι) : 0 < p i ⬝ᵥ back M s r := by
    rw [back_apply]
    exact mul_pos (inv_pos.mpr (sqrt_pos.mpr h.pos)) (hs i)
  unfold Guard at out
  obtain ⟨n,U,hu⟩ := anchor_bank out
  have hb : ChartFor (target M B r) (back M s r) U := hu
  have hbp (i : ι) : 0 < form (target M B r) (p i) (p i) := by
    have hl := h.loss.dotProduct_mulVec_nonneg (p i)
    rw [star_trivial,sub_mulVec,dotProduct_sub] at hl
    exact (hp i).trans_le (sub_nonneg.mp hl)
  have hpos (i j : ι) : 0 < form (target M B r) (p i) (p j) := by
    rw [hb.rep (hbp i).le (hbp j).le]
    exact mul_pos (mul_pos (hx i) (hx j)) (sub_pos.mpr
      (abs_lt.mp (dot_abs (hb.interior (hbp i)) (hb.interior (hbp j)))).2)
  have eq (i j : ι) : logCost (form B) (M *ᵥ p i) (M *ᵥ p j) =
      logCost (form (target M B r)) (p i) (p j) - log r := by
    rw [logCost,pull_form h.normalized,log_mul h.pos.ne' (hpos i j).ne',logCost]
    ring
  apply le_trans _ (psd_log out h.loss p hp hx hc)
  exact le_of_eq (by simp only [energy,cross,eq,mul_sub,sum_sub_distrib,←sum_mul,
    ←mul_sum,hc,mul_zero,zero_mul,sub_zero])

theorem selected (h : Step A B M r) (guard : Guard B s) (m : ∀ j k, 0 ≤ M j k)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) (c : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (xx : ∀ y k, 0 ≤ x y k)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * p i k * F (g i) = 0)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y)) :
    let E := energy (likelihoodCost B g (update M ∘ p) (update M ∘ x))
      (fun i => c i * (retained M (p i) / retained M (x (g i)))) id
    0 ≤ E ∧ E ≤ energy (likelihoodCost A g p x) c id := by
  have hk (i : ι) (hz : retained M (p i) / retained M (x (g i)) = 0) :
      p i ⬝ᵥ back M s r = 0 := by
    rcases div_eq_zero_iff.mp hz with h0|h0
    · rw [back_apply,killed m (pp i) h0,zero_dotProduct,mul_zero]
    have hh := h.loss.dotProduct_mulVec_nonneg (x (g i))
    rw [star_trivial,sub_mulVec,dotProduct_sub] at hh
    have hb : 0 < form (target M B r) (x (g i)) (x (g i)) :=
      (hx (g i)).trans_le (sub_nonneg.mp hh)
    have hf := pull_form h.normalized (x (g i)) (x (g i))
    rw [killed m (xx _) h0,form,zero_dotProduct] at hf
    exact ((mul_pos h.pos hb).ne' hf.symm).elim
  dsimp only
  rw [normalized_cost h.normalized h.pos]
  have hm := selected_psd (h.guard guard) h.loss g p x c _ cal hp hx hk
  have ident : selectedCost A g p x (fun _ => 1) = likelihoodCost A g p x := by
    funext i j
    simp only [selectedCost,mul_one,div_one,likelihoodCost]
  rw [ident] at hm
  exact hm


/-- Physical normalization also composes. A killed record stays killed;
the chosen zero-mass representative here is the zero vector. -/
theorem retained_comp (m : ∀ i j, 0 ≤ M i j) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    retained M z * retained N (update M z) = retained (N*M) z := by
  by_cases h : retained M z = 0
  · rw [h,zero_mul]
    unfold retained
    rw [←mulVec_mulVec,killed m hz h,mulVec_zero]
    simp
  rw [update]
  conv_lhs => rhs;rw [retained]
  conv_rhs => rw [retained]
  rw [←mulVec_mulVec,mulVec_smul]
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,mul_inv_cancel_left₀ h]

theorem update_comp (N : Matrix K J ℝ) (m : ∀ i j, 0 ≤ M i j)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) :
    update N (update M z) = update (N*M) z := by
  conv_lhs => rw [update]
  conv_rhs => rw [update]
  rw [←retained_comp m z hz (N:=N),←mulVec_mulVec]
  conv_lhs => rhs;rw [update,mulVec_smul]
  rw [smul_smul,mul_inv,mul_comm]

theorem weights_comp (N : Matrix K J ℝ) (m : ∀ i j, 0 ≤ M i j)
    (z x : I → ℝ) (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i) :
    (retained M z/retained M x) * (retained N (update M z)/retained N (update M x)) =
      retained (N*M) z/retained (N*M) x := by
  rw [div_mul_div_comm,retained_comp m z hz,retained_comp m x hx]

end Step
end Response.QRS.Gram
#print axioms Response.QRS.Gram.Step.update_comp
#print axioms Response.QRS.Gram.Step.weights_comp
#print axioms Response.QRS.Gram.Step.comp
#print axioms Response.QRS.Gram.Step.guard_input
#print axioms Response.QRS.Gram.Step.raw
#print axioms Response.QRS.Gram.Step.selected
