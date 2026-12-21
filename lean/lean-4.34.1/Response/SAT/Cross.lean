module

public import Response.SAT.Closed
@[expose] public section
open Real
noncomputable section
namespace Response.SAT.Reflection
open Disk Observation
variable {ι : Type} [Fintype ι]

def total (a b c d : ℝ) := a*d+b*c-a*b*c*d
def base (a b c d : ℝ) := (a+b)*(c+d)/2
def core (a b c d : ℝ) :=
  let w := total a b c d
  logCost w - w*log (a+b) - w*log (c+d) + w*(log 2-1) + base a b c d

theorem factor (a b c d : ℝ) :
    total a b c d = base a b c d * (1-(skew a b*skew c d + 2*(prod a b*prod c d))) ∨
    a+b = 0 ∨ c+d = 0 := by
  by_cases ha : a+b = 0
  · exact .inr (.inl ha)
  by_cases hc : c+d = 0
  · exact .inr (.inr hc)
  left
  unfold total base skew prod
  field_simp
  ring

theorem fact {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    total a b c d = base a b c d * (1-(skew a b*skew c d + 2*(prod a b*prod c d))) := by
  rcases factor a b c d with h|h|h
  · exact h
  · rw [show a = 0 by linarith,show b = 0 by linarith]
    simp [total,base]
  rw [show c = 0 by linarith,show d = 0 by linarith]
  simp [total,base]

theorem rewrite_core {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    core a b c d =
      let s := skew a b*skew c d + 2*(prod a b*prod c d)
      (logCost (1-s) + s)*base a b c d := by
  by_cases e : a+b = 0
  · rw [show a = 0 by linarith,show b = 0 by linarith]
    simp [core,total,base,logCost]
  by_cases f : c+d = 0
  · rw [show c = 0 by linarith,show d = 0 by linarith]
    simp [core,total,base,logCost]
  have hl : log (base a b c d) = log (a+b)+log (c+d)-log 2 := by
    rw [base,log_div (mul_ne_zero e f) (by norm_num),log_mul e f]
  simp only [core,fact ha hb hc hd,log_split]
  rw [show logCost (base a b c d) = base a b c d * (log (a+b)+log (c+d)-log 2) by
    rw [logCost,hl]]
  ring

theorem kernel (a b A B : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hA : ∀ i, A i ∈ Set.Ioc (0:ℝ) 1) (hB : ∀ i, B i ∈ Set.Ioc (0:ℝ) 1) :
    Positive (fun i j => core (a i) (b i) (a j) (b j) / total (A i) (B i) (A j) (B j)) := by
  have hh (i j : ι) : |ang A B i j| < 1 := by
    linarith [inner A B i j,size_lt (hA i) (hB i),size_lt (hA j) (hB j)]
  have he (i j : ι) : |ang a b i j| ≤ 1 := by
    linarith [inner a b i j,size_le (ha i) (hb i),size_le (ha j) (hb j)]
  unfold ang at hh he
  have hp := (closed (reciprocal _ _ hh) _ _ he).scale (fun i => (a i+b i)/(A i+B i))
  convert hp using 1
  funext i j
  rw [rewrite_core (ha i).1 (hb i).1 (ha j).1 (hb j).1,
    fact (hA i).1.le (hB i).1.le (hA j).1.le (hB j).1.le]
  simp only [base,dot,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.kernel
