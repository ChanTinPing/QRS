module

public import Response.Regular.BasicWeights
public import Response.Regular.CappedSoftRow
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C]

theorem wild_upper {k e : ℝ} {r m y : Labels C → ℝ}
    (hk : 10^50 ≤ k) (ec : e ≤ 3)
    (nr : ∀ i, 0 ≤ r i) (unit : ∑ i, r i = 1) (ny : ∀ i, 0 ≤ y i)
    (row : (∑ j, r (none,j)) ≤ 4/k) (col : (∑ i, r (i,none)) ≤ 4/k)
    (cap : ∀ i, y i ≤ (1+1/10^20)*r i)
    (hard : ∀ i, hardPair i = true → m i ≤ (1+1/10^20)*y i)
    (rest : ∀ S : Finset (Labels C), (∑ b ∈ S, |m b-y b|) ≤
      3*√(∑ b ∈ S, y b)*√e + 2*(1/10^20)*e) :
    (∑ b, m b) ≤ 1+1/10^18 := by
  let S := Finset.univ.filter fun b : Labels C => hardPair b = false
  have kp : 0 < k := by linarith
  have total : (∑ b, y b) ≤ 1+1/10^20 := by
    have a := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => cap b)
    rwa [← Finset.mul_sum,unit,mul_one] at a
  have wt : (∑ b ∈ S, r b) ≤ 8/k := by
    unfold S
    rw [Finset.sum_filter]
    convert soft_weight nr row col using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases e : hardPair i <;> simp [softRow,e]
  have low : (∑ b ∈ S, y b) ≤ (1/10^21)^2 := by
    have a := Finset.sum_le_sum (s:=S) (fun b _ => cap b)
    rw [← Finset.mul_sum] at a
    have u : 8/k ≤ (1:ℝ)/10^45 := (div_le_iff₀ kp).mpr (by linarith)
    linarith only [a,wt,u]
  have h := Real.sqrt_le_iff.mpr ⟨by norm_num,low⟩
  have g : √e ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have u (i) : m i ≤ (1+1/10^20)*y i + if hardPair i = false then |m i-y i| else 0 := by
    cases v : hardPair i
    · simp only [↓reduceIte]; linarith only [le_abs_self (m i-y i),ny i]
    · simpa using hard i v
  have a := Finset.sum_le_sum (s:=Finset.univ) fun b _ => u b
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter] at a
  linarith only [a,rest S,total,ec,mul_le_mul h g (sqrt_nonneg _) (by norm_num)]

end Response.Regular
