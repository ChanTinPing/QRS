module

public import SATReverseEntropyReference
public import SATEnergyBareShapeRead
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Exact reference length on ordered bare Poisson shapes: unary
arm counts followed by the original recursively ordered child
records. The reference masses sum to one by the geometric series,
not by assuming finiteness of the true shape entropy. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def armCodeLength {X : Type} (L : X→ℕ) (v : CountedReport X) : ℕ :=
  v.1+1+∑ j : Fin v.1,L (v.2 j)

def bareCodeLength : (n : ℕ)→BareShape n→ℕ
  | 0,_ => 0
  | n+1,p =>
    let L := fun z : BareShape n×BareShape n => bareCodeLength n z.1+bareCodeLength n z.2
    armCodeLength L p.1 + armCodeLength L p.2

theorem binaryReference_add (n m : ℕ) :
    referenceBinaryLength (n+m)=referenceBinaryLength n*referenceBinaryLength m := by
  unfold referenceBinaryLength
  exact pow_add _ _ _

theorem binaryReference_prod (n : ℕ) {X : Type*}
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] (q : X→ℝ≥0∞)
    (hq : (∑' x,q x)=1) :
    (∑' f : Fin n→X,∏ i,q (f i))=1 := by
  let μ : Measure X := Measure.sum (fun x => q x • Measure.dirac x)
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
      using hq⟩
  have h1 (x : X) : μ {x}=q x := Measure.sum_smul_dirac_singleton
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hν : (∑' f : Fin n→X,ν {f})=1 := by
    have hD := congrArg (fun (m : Measure (Fin n→X))=>m Set.univ) (Measure.sum_smul_dirac ν)
    rw [Measure.sum_apply _ MeasurableSet.univ] at hD
    simpa only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one,measure_univ]
      using hD
  have he (f : Fin n→X) : ν {f}=∏ i,q (f i) := by
    unfold ν
    rw [Measure.pi_singleton]
    simp only [h1]
  simpa only [he] using hν

theorem armCodeReference_mass {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (L : X→ℕ) (h : (∑' x,referenceBinaryLength (L x))=1) :
    (∑' a : CountedReport X,referenceBinaryLength (armCodeLength L a))=1 := by
  have hB (k : ℕ) :
      (∑' f : Fin k→X, referenceBinaryLength (armCodeLength L ⟨k,f⟩)) =
        (1/2:ℝ≥0∞)^(k+1) := by
    unfold armCodeLength referenceBinaryLength
    simp_rw [pow_add,← Finset.prod_pow_eq_pow_sum, pow_one]
    have ht := binaryReference_prod k (fun x=>referenceBinaryLength (L x)) h
    unfold referenceBinaryLength at ht
    calc _ = (1/2:ℝ≥0∞)^k * (1/2) * (∑' f : Fin k→X,∏ i,(1/2:ℝ≥0∞)^(L (f i))) := by
              rw [ENNReal.tsum_mul_left]
         _ = _ := by rw [ht,mul_one]
  rw [(_root_.tsum_sigma' (α := ENNReal)) (fun a : CountedReport X => referenceBinaryLength (armCodeLength L a))]
  simp_rw [hB]
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem productCodeReference_mass {X Y : Type*} (l : X→ℕ) (m : Y→ℕ)
    (hL : (∑' x,referenceBinaryLength (l x))=1)
    (hM : (∑' y,referenceBinaryLength (m y))=1) :
    (∑' p : X×Y,referenceBinaryLength (l p.1 + m p.2))=1 := by
  simp_rw [binaryReference_add]
  rw [(_root_.tsum_prod' (α := ENNReal))]
  simp_rw [ENNReal.tsum_mul_left,hM,mul_one]
  exact hL

theorem bareCodeReference_mass (n : ℕ) :
    (∑' p : BareShape n,referenceBinaryLength (bareCodeLength n p))=1 := by
  induction n with
  | zero => simp [bareCodeLength,referenceBinaryLength,tsum_fintype]
  | succ n ih =>
    let L := fun p : BareShape n×BareShape n => bareCodeLength n p.1+bareCodeLength n p.2
    have h := productCodeReference_mass (bareCodeLength n) (bareCodeLength n) ih ih
    let _ : MeasurableSingletonClass (CountedReport (BareShape n×BareShape n)) := countedReport_singleton
    exact productCodeReference_mass (armCodeLength L) (armCodeLength L)
      (armCodeReference_mass L h) (armCodeReference_mass L h)

#print axioms bareCodeReference_mass
end Response.SATModel.ReverseReport

