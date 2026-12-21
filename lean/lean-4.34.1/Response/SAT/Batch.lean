module

public import Response.SAT.Path
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {μ ν : ChannelLaw} {d s t : ℝ}

def stepLaw (M : ChannelLaw) : ℕ → ChannelLaw
 | 0 => ⟨Measure.dirac (fullValue,fullValue), inferInstance⟩
 | j+1 => pushPair mult_cont (stepLaw M j) M

def batch (d : ℝ) (M : ChannelLaw) := poissonMix d (stepLaw M)
def hit (μ ν : ChannelLaw) := pushPair avoid_cont μ ν

theorem batch_hit (d : ℝ) (μ : ChannelLaw) :
    batch d (hit μ μ) = armPair d μ := by
  unfold batch armPair
  congr 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [stepLaw,branch,ih]; rfl

theorem step_moment (M : ChannelLaw) (i j n : ℕ) :
    mixed (stepLaw M n) i j = (mixed M i j)^n := by
  induction n with
  | zero => simp [mixed,stepLaw,fullValue,mono]
  | succ n ih => rw [stepLaw,mult_mixed,ih,pow_succ]

theorem batch_moment (hd : 0 ≤ d) (M : ChannelLaw) (i j : ℕ) :
    mixed (batch d M) i j = exp (d*(mixed M i j - 1)) := by
  have h := poisson_sum d (stepLaw M) (compact_int (mono_cont i j))
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := mixed M i j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*a)).mul_left (exp (-d))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun fun n => ?_
  change ER.poissonMass d n * mixed (stepLaw M n) i j = exp (-d) * ((d*a)^n/(n.factorial:ℝ))
  rw [step_moment,ER.poissonMass,mul_pow]
  dsimp [a]
  ring

def merge := pushPair mult_cont

theorem merge_assoc (A B C : ChannelLaw) : merge (merge A B) C = merge A (merge B C) := by
  apply mixed_ext
  intro i j
  simp only [merge,mult_mixed,mul_assoc]

theorem merge_comm (A B : ChannelLaw) : merge A B = merge B A := by
  apply mixed_ext
  intro i j
  simp only [merge,mult_mixed,mul_comm]

theorem mid_batch (hd : 0 ≤ d) (M N : ChannelLaw) (hs : s ∈ segment) (ht : t ∈ segment) :
    merge (batch (d/2) (along M N s)) (batch (d/2) (along M N t)) =
      batch d (along M N ((s+t)/2)) := by
  apply mixed_ext
  intro i j
  have hv : (s+t)/2 ∈ segment := ⟨by linarith [hs.1,ht.1],by linarith [hs.2,ht.2]⟩
  have hz (x : ℝ) (hx : x ∈ segment) :
      mixed (along M N x) i j = (1-x)*mixed M i j+x*mixed N i j := by
    rw [along_eq M N hx]
    exact mix_integral M N _ (mono_cont i j)
  rw [merge,mult_mixed,batch_moment (div_nonneg hd zero_le_two),batch_moment (div_nonneg hd zero_le_two),
    batch_moment hd,← exp_add,hz _ hs,hz _ ht,hz _ hv]
  congr 1
  ring

def calibrated (ρ : Law) (M : ChannelLaw) := Calibrated (pushScalar avoid_cont ρ ρ) M

theorem calibrated.step {M : ChannelLaw} (h : calibrated ρ M) (n : ℕ) :
    Calibrated (priorBranch ρ n) (stepLaw M n) := by
  induction n with
  | zero =>
    intro g _
    simp [stepLaw,priorBranch,fullValue]
  | succ n ih => exact ih.push h mult_cont mult_affine

theorem calibrated.batch_law {M : ChannelLaw} (h : calibrated ρ M) (d : ℝ) :
    Calibrated (armPrior d ρ) (batch d M) := poisson_calibrated h.step d

theorem calibrated.line {M N : ChannelLaw} (h : calibrated ρ M) (g : calibrated ρ N) (t : ℝ) :
    calibrated ρ (along M N t) := Calibrated.along h g _

theorem calibrated_hit (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) :
    calibrated ρ (hit μ ν) := hm.push hn avoid_cont avoid_affine
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.mid_batch
