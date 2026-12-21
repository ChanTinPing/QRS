module

public import Response.QRS.Gram.Selected
public import Mathlib.Analysis.InnerProductSpace.Positive
@[expose] public section

/-!
# Comparing raw and selected energies by two positive semidefinite matrices

B is the pulled-back output compatibility in the units of A. The two
certificates are the residual of the positive anchor and the loss B-A.
For linear response tables the scale and normalization are handled
before applying any comparison. No invertibility is needed.

The quadratic inequalities themselves are algebraic. For probability
tables use nonnegative masses and compatibilities; the conditional
report selection rate divides the likelihood and multiplies the signed
weights. Priors retain their original law.
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Matrix Real

variable {X ι I J K : Type} [Fintype ι] [Fintype I] [Fintype J] [Fintype K]

def form (A : Matrix I I ℝ) (p q : I → ℝ) := p ⬝ᵥ (A *ᵥ q)

def bank (U : J → I → ℝ) (p : I → ℝ) (j : J) := p ⬝ᵥ U j

def normBank (s : I → ℝ) (U : J → I → ℝ) (p : I → ℝ) (j : J) :=
  bank U p j / (p ⬝ᵥ s)

theorem psd_bank {D : Matrix I I ℝ} (h : D.PosSemidef) :
    ∃ (n : ℕ) (V : Fin n → I → ℝ), ∀ p q, form D p q = dot (bank V) p q := by
  obtain ⟨n,V,he⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  refine ⟨n,V,fun p q => ?_⟩
  simp only [form,he,sum_mulVec,dotProduct_sum,vecMulVec_mulVec,dotProduct_smul,
    star_trivial,dot,bank]
  exact sum_congr rfl fun _ _ => by rw [dotProduct_comm _ q]; rfl

theorem anchor_bank {B : Matrix I I ℝ} {s : I → ℝ}
    (h : (vecMulVec s s - B).PosSemidef) :
    ∃ (n : ℕ) (U : Fin n → I → ℝ),
      ∀ p q, form B p q = (p ⬝ᵥ s)*(q ⬝ᵥ s) - dot (bank U) p q := by
  obtain ⟨n,U,he⟩ := psd_bank h
  refine ⟨n,U,fun p q => ?_⟩
  rw [← he,form,form,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,dotProduct_smul,
    dotProduct_comm s q]
  exact (sub_sub_cancel _ _).symm

def pairBank (U : J → I → ℝ) (V : K → I → ℝ) : J ⊕ K → I → ℝ :=
  Sum.elim U V

theorem norm_split (s : I → ℝ) (U : J → I → ℝ) (V : K → I → ℝ) (p q : I → ℝ) :
    dot (normBank s (pairBank U V)) p q =
      dot (normBank s U) p q + dot (normBank s V) p q := by
  rw [dot,Fintype.sum_sum_type]
  rfl

def ChartFor (A : Matrix I I ℝ) (s : I → ℝ) (U : J → I → ℝ) : Prop :=
  ∀ p q, form A p q = (p ⬝ᵥ s)*(q ⬝ᵥ s) - dot (bank U) p q

theorem psd_charts {A B : Matrix I I ℝ} {s : I → ℝ}
    (out : (vecMulVec s s - B).PosSemidef) (loss : (B-A).PosSemidef) :
    ∃ (n k : ℕ) (U : Fin n → I → ℝ) (V : Fin k → I → ℝ),
      ChartFor B s U ∧ ChartFor A s (pairBank U V) := by
  obtain ⟨n,U,hu⟩ := anchor_bank out
  obtain ⟨k,V,hv⟩ := psd_bank loss
  refine ⟨n,k,U,V,hu,fun p q => ?_⟩
  have h := hv p q
  have e : form (B-A) p q = form B p q - form A p q := by
    rw [form,sub_mulVec,dotProduct_sub]
    rfl
  have h' : dot (bank (pairBank U V)) p q = dot (bank U) p q + dot (bank V) p q := by
    rw [dot,Fintype.sum_sum_type]
    rfl
  rw [e,hu] at h
  rw [h']
  linarith only [h]

variable {A B : Matrix I I ℝ} {s : I → ℝ} {U : J → I → ℝ} {V : K → I → ℝ}

theorem ChartFor.vanish (ha : ChartFor A s U) {p : I → ℝ} (hp : 0 ≤ form A p p)
    (hz : p ⬝ᵥ s = 0) (k : J) : bank U p k = 0 := by
  rw [ha,hz,zero_mul,zero_sub,neg_nonneg,dot] at hp
  have h := (single_le_sum (f := fun j => bank U p j * bank U p j)
    (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans hp
  nlinarith

theorem ChartFor.restore (ha : ChartFor A s U) {p : I → ℝ} (hp : 0 ≤ form A p p)
    (k : J) : (p ⬝ᵥ s) * normBank s U p k = bank U p k := by
  by_cases hz : p ⬝ᵥ s = 0
  · rw [hz,zero_mul,ha.vanish hp hz]
  rw [normBank,mul_div_cancel₀ _ hz]

theorem ChartFor.rep (ha : ChartFor A s U) {p q : I → ℝ}
    (hp : 0 ≤ form A p p) (hq : 0 ≤ form A q q) :
    form A p q = (p ⬝ᵥ s)*(q ⬝ᵥ s)*(1-dot (normBank s U) p q) := by
  rw [ha p q,mul_sub,mul_one,dot,dot,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← ha.restore hp k,← ha.restore hq k]
  ring

theorem ChartFor.interior (ha : ChartFor A s U) {p : I → ℝ} (hp : 0 < form A p p) :
    dot (normBank s U) p p < 1 := by
  rw [ha.rep hp.le hp.le] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (mul_self_nonneg _))

theorem ChartFor.closed (ha : ChartFor A s U) {p : I → ℝ} (hp : 0 ≤ form A p p) :
    dot (normBank s U) p p ≤ 1 := by
  by_cases hz : p ⬝ᵥ s = 0
  · simp [dot,normBank,hz]
  rw [ha.rep hp hp] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (mul_self_pos.mpr hz))

/-- Testing negativity on the hyperplane through an anchor is equivalent
to positivity of the residual square. No eigenvalue computation enters
either direction of the test. -/
theorem anchor_iff {e : I → ℝ} (sym : B.IsSymm) (unit : form B e e = 1) :
    (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef ↔
      ∀ z, form B z e = 0 → form B z z ≤ 0 := by
  have hq (z : I → ℝ) :
      star z ⬝ᵥ ((vecMulVec (B *ᵥ e) (B *ᵥ e) - B) *ᵥ z) =
        form B z e * form B z e - form B z z := by
    rw [star_trivial,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,
      dotProduct_smul,dotProduct_comm _ z]
    rfl
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_,h⟩ z hz
    have hh := h z
    rwa [hq,hz,zero_mul,zero_sub,neg_nonneg] at hh
  refine fun h => ⟨?_,fun z => ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial,Matrix.sub_apply,Matrix.sub_apply,sym.apply i j,
      vecMulVec_apply,vecMulVec_apply,mul_comm]
  let a := form B z e
  have h₁ : form B (z - a • e) e = 0 := by
    rw [form,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    change a - a * form B e e = 0
    rw [unit,mul_one,sub_self]
  have h₂ : e ⬝ᵥ (B *ᵥ z) = a := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,show Bᵀ = B from sym,
      dotProduct_comm]
    rfl
  have hh := h _ h₁
  have hu : e ⬝ᵥ (B *ᵥ e) = 1 := unit
  rw [form,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,h₂,hu] at hh
  rw [hq]
  change form B z z - a * a - a * (a - a * 1) ≤ 0 at hh
  change 0 ≤ a * a - form B z z
  linarith

theorem psd_log (out : (vecMulVec s s - B).PosSemidef) (loss : (B-A).PosSemidef)
    (p : ι → I → ℝ) (hp : ∀ i, 0 < form A (p i) (p i))
    (hs : ∀ i, 0 < p i ⬝ᵥ s) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost (form B)) c p ≤ energy (logCost (form A)) c p := by
  obtain ⟨n,k,U,V,hb,ha⟩ := psd_charts out loss
  have hbp (i : ι) : 0 < form B (p i) (p i) := by
    have h := loss.dotProduct_mulVec_nonneg (p i)
    rw [star_trivial,sub_mulVec,dotProduct_sub] at h
    exact (hp i).trans_le (sub_nonneg.mp h)
  exact log_project (b := fun i j => form A (p i) (p j))
    (d := fun i j => form B (p i) (p j)) (fun i => p i ⬝ᵥ s)
    (fun i => p i ⬝ᵥ s) (normBank s (pairBank U V) ∘ p)
    (normBank s U ∘ p) (normBank s V ∘ p) hs hs
    (fun i => ha.interior (hp i)) (fun i => hb.interior (hbp i))
    (fun i j => ha.rep (hp i).le (hp j).le)
    (fun i j => hb.rep (hbp i).le (hbp j).le)
    (fun i j => norm_split s U V (p i) (p j)) id hc

def selectedCost (A : Matrix I I ℝ) (g : ι → X) (p : ι → I → ℝ)
    (x : X → I → ℝ) (m : ι → ℝ) (i j : ι) :=
  entropy ((form A (p i) (p j) / form A (x (g i)) (x (g j))) / (m i * m j))

omit [Fintype ι] in
theorem ChartFor.cost (ha : ChartFor A s U) (g : ι → X) (p : ι → I → ℝ)
    (x : X → I → ℝ) (m : ι → ℝ)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y)) :
    selectedCost A g p x m = channelCost g (normBank s U ∘ p)
      (normBank s U ∘ x) (fun i => ((p i ⬝ᵥ s)/(x (g i) ⬝ᵥ s))/(m i)) := by
  funext i j
  have f {Y : Type} (a : Y → I → ℝ) (r t : Y) :
      dot (normBank s U ∘ a) r t = dot (normBank s U) (a r) (a t) := rfl
  rw [selectedCost,ha.rep (hp i) (hp j),ha.rep (hx _).le (hx _).le,channelCost,f,f]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem selected_psd (out : (vecMulVec s s - B).PosSemidef) (loss : (B-A).PosSemidef)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) (c m : ι → ℝ)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * p i k * F (g i) = 0)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y))
    (hm : ∀ i, m i = 0 → p i ⬝ᵥ s = 0) :
    let E := energy (selectedCost B g p x m) (fun i => c i * m i) id
    0 ≤ E ∧ E ≤ energy (selectedCost A g p x (fun _ => 1)) c id := by
  obtain ⟨n,k,U,V,hb,ha⟩ := psd_charts out loss
  have more (z : I → ℝ) : form A z z ≤ form B z z := by
    have h := loss.dotProduct_mulVec_nonneg z
    rw [star_trivial,sub_mulVec,dotProduct_sub] at h
    exact sub_nonneg.mp h
  let t (i : ι) := (p i ⬝ᵥ s)/(x (g i) ⬝ᵥ s)
  have b : Balanced g (normBank s (pairBank U V) ∘ p) (fun i => c i*t i) := by
    apply balance_chart p _ c _ cal (fun y j => s j / (x y ⬝ᵥ s))
      (fun l y j => pairBank U V l j / (x y ⬝ᵥ s))
    · intro i
      simp only [t,dotProduct,sum_div,mul_div_assoc]
    · intro i l
      dsimp only [t,Function.comp_apply]
      rw [div_mul_eq_mul_div,ha.restore (hp i),bank]
      simp only [dotProduct,sum_div,mul_div_assoc]
  have hz (i : ι) (h : m i = 0) : t i = 0 := by simp [t,hm i h]
  dsimp only
  rw [hb.cost g p x m (fun i => (hp i).trans (more _)) (fun y => (hx y).trans_le (more _)),
    ha.cost g p x _ hp hx]
  simp only [div_one]
  exact selected_project (normBank s (pairBank U V) ∘ x) (normBank s U ∘ p)
    (normBank s V ∘ p) (normBank s U ∘ x) (normBank s V ∘ x) c t m b hz
    (fun i => ha.closed (hp i)) (fun y => ha.interior (hx y))
    (fun i j => norm_split s U V (p i) (p j)) (fun y z => norm_split s U V (x y) (x z))

#print axioms anchor_iff
#print axioms psd_charts
#print axioms psd_log
#print axioms selected_psd
end Response.QRS.Gram
