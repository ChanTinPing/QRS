module

public import CriticalQueryActualLateReferenceDrift
public import CriticalQueryLiftedBoundedMGF
@[expose] public section

/-! The literal capped reference scheduler has sub-Gaussian centered
integer increments at deterministic offsets; the temporal filtration is
the observed count history, not a conditioned terminal histogram. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def ordinalIntegerIncrement {W : ℕ} : IntegerAction W→ℝ
  | none => 0
  | some k => (k.val:ℝ)-1

def literalReferenceMeanIncrement (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W)) : ℝ :=
  pathMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h) ordinalIntegerIncrement

def literalReferenceCountInnovation (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (sgn : ℝ) (h : List (IntegerAction W)) (a : IntegerAction W) : ℝ :=
  sgn*(ordinalIntegerIncrement a-literalReferenceMeanIncrement W C r p hp hp1 h)

theorem literal_reference_integer_increment_mgf (W C r : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (h : List (IntegerAction W))
    (sgn θ : ℝ) (hs : |sgn|≤1) (hθ : |θ| *(2*((C:ℝ)+1))≤1) :
    pathMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h)
      (fun a=>Real.exp (θ*literalReferenceCountInnovation W C r p hp hp1 sgn h a))≤
    Real.exp (4*θ^2*((C:ℝ)+1)^2) := by
  let Q : FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h
  have hB : ∀ a,0<Q.mass a → |ordinalIntegerIncrement a|≤(C:ℝ)+1 := by
    intro a ha
    have hS:=literal_reference_support_good r C p hp hp1 h a ha
    cases a with
    | none => simp [ordinalIntegerIncrement]; positivity
    | some k =>
      have hkc : (k.val:ℝ)≤(C:ℝ) := by exact_mod_cast hS.2
      apply abs_le.mpr
      simp only [ordinalIntegerIncrement]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) C,Nat.cast_nonneg (α:=ℝ) k.val]
  have hθ' : |θ*sgn| *(2*((C:ℝ)+1))≤1 := by
    rw [abs_mul]
    calc
      _ ≤ (|θ| *1)*(2*((C:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (by positivity)
      _ ≤ _ := by simpa only [mul_one] using hθ
  have hex : ∀ a,θ*literalReferenceCountInnovation W C r p hp hp1 sgn h a=
      (θ*sgn)*(ordinalIntegerIncrement a-pathMean Q ordinalIntegerIncrement) := by
    intro a
    simp only [literalReferenceCountInnovation,literalReferenceMeanIncrement,Q]
    ring
  simp_rw [hex]
  apply (pathMean_bounded_centered_exp Q ordinalIntegerIncrement _ _ hB hθ').trans
  apply Real.exp_le_exp.mpr
  have h2 : sgn^2≤1 := by
    rw [←sq_abs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0≤1+|sgn|)]
  calc
    _ = (4*θ^2*((C:ℝ)+1)^2)*sgn^2 := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (by positivity : 0≤4*θ^2*((C:ℝ)+1)^2)

theorem literal_reference_simultaneous_integer_windows {I : Type*} [Fintype I]
    (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (sgn : I→ℝ)
    (hs : ∀ i,|sgn i|≤1) (check : I→ℕ→Bool)
    (R ℓ : ℝ) (hR : 0<R) (hℓ : 0≤ℓ) (hℓR : ℓ≤R)
    (n j : ℕ) (h : List (IntegerAction W))
    (hcnt : ∀ i,(selectedCount (check i) n j:ℝ)≤R) :
    eventMass (pathLaw (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)) h n)
      (fun w=>∃ i,intervalThreshold ((C:ℝ)+1) 1 R ℓ≤
        score (literalReferenceCountInnovation W C r p hp hp1 (sgn i)) (check i) n j h w)≤
      (Fintype.card I:ℝ)*Real.exp (-ℓ) := by
  apply simultaneous_fifo_interval_control _ _ _ _ _ _ _ (by positivity) (by norm_num) hR hℓ
    (by rwa [one_mul]) _ _ _ hcnt
  intro i t ht hs'
  simpa only [mul_one] using literal_reference_integer_increment_mgf W C r p hp hp1 hs' (sgn i) t (hs i) ht

#print axioms literal_reference_simultaneous_integer_windows
end
end JSP960.CriticalQuery.FixedSample
