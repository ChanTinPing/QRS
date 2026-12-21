module

public import CriticalQueryDelayedMarkHazard
@[expose] public section

/-! Finite total variation at categorical readouts, with expectation
rather than worst-case costs. This is the compositional distance used
by the exact surplus-mark stitch. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def halfMassL1 (P Q : FiniteLaw A) : ℝ := (∑ a,|P.mass a-Q.mass a|)/2

theorem halfMassL1_nonneg (P Q : FiniteLaw A) : 0≤halfMassL1 P Q := by
  unfold halfMassL1
  positivity

theorem eventTV_of_halfMassL1 (P Q : FiniteLaw A) : EventTVBound P.mass Q.mass (halfMassL1 P Q) := by
  classical
  intro s
  let S := fun a=>P.mass a-Q.mass a
  have hTotal : ∑ a,S a=0 := by unfold S; rw [sum_sub_distrib,P.total,Q.total,sub_self]
  have hDisj : Disjoint s (univ\s) := disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
  have hUn : s ∪ (univ\s)=univ := by
    ext x
    simp only [mem_union,mem_sdiff,mem_univ,true_and,or_not]
  have hsplit : (∑ a∈s,S a)+(∑ a∈univ\s,S a)=∑ a,S a := by
    rw [←sum_union hDisj,hUn]
  have hsplit' : (∑ a∈s,|S a|)+(∑ a∈univ\s,|S a|)=∑ a,|S a| := by
    rw [←sum_union hDisj,hUn]
  have h0 : (∑ a∈s,S a)=-(∑ a∈univ\s,S a) := by linarith [hsplit,hTotal]
  have h1 := abs_sum_le_sum_abs S s
  have h2 := abs_sum_le_sum_abs S (univ\s)
  rw [h0,abs_neg] at h1
  have h3 : 2*|(∑ a∈s,S a)|≤∑ a,|S a| := by rw [h0,abs_neg]; linarith only [h1,h2,hsplit']
  rw [←sum_sub_distrib]
  change |∑ a∈s,S a|≤halfMassL1 P Q
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith only [h3])

def categoricalHazard (a : A→ℝ) (ha : ∀ i,0≤a i) (hs : (∑ i,a i)≤1) : FiniteLaw (Option A) where
  mass
    | none => 1-∑ i,a i
    | some i => a i
  nonneg z := by cases z; exact sub_nonneg.mpr hs; exact ha _
  total := by rw [Fintype.sum_option]; simp

theorem categorical_halfMassL1_le (a b : A→ℝ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    (hA : (∑ i,a i)≤1) (hB : (∑ i,b i)≤1) :
    halfMassL1 (categoricalHazard a ha hA) (categoricalHazard b hb hB)≤hazardL1 a b := by
  unfold halfMassL1
  rw [Fintype.sum_option]
  change (|1-(∑ i,a i)-(1-(∑ i,b i))|+(∑ i,|a i-b i|))/2≤_
  have he : 1-(∑ i,a i)-(1-(∑ i,b i))=-(∑ i,(a i-b i)) := by rw [sum_sub_distrib]; ring
  rw [he,abs_neg]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by unfold hazardL1; linarith only [abs_sum_le_sum_abs (fun i=>a i-b i) univ])

theorem halfMassL1_join (P Q : FiniteLaw A) (K L : A→FiniteLaw B) :
    halfMassL1 (join P K) (join Q L) ≤ halfMassL1 P Q + pathMean P (fun a=>halfMassL1 (K a) (L a)) := by
  have H : ∀ a b,
      |P.mass a*(K a).mass b-Q.mass a*(L a).mass b| ≤
      P.mass a*|(K a).mass b-(L a).mass b|+|P.mass a-Q.mass a| * (L a).mass b := by
    intro a b
    have he : P.mass a*(K a).mass b-Q.mass a*(L a).mass b=
        P.mass a*((K a).mass b-(L a).mass b)+(P.mass a-Q.mass a)*(L a).mass b := by ring
    rw [he]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (P.nonneg a),abs_of_nonneg ((L a).nonneg b)])
  unfold halfMassL1
  rw [Fintype.sum_prod_type]
  have hS := sum_le_sum (s:=(univ : Finset A)) (fun a _=>sum_le_sum (s:=(univ : Finset B)) (fun b _=>H a b))
  simp only [sum_add_distrib,←mul_sum,FiniteLaw.total,mul_one] at hS
  unfold pathMean
  simp only [join]
  have hEq : (∑ a,P.mass a*((∑ b,|(K a).mass b-(L a).mass b|)/2)) =
      (∑ a,P.mass a*(∑ b,|(K a).mass b-(L a).mass b|))/2 := by
    simp only [sum_div,mul_div_assoc]
  rw [hEq]
  linarith only [hS]

#print axioms categorical_halfMassL1_le
#print axioms halfMassL1_join
end
end JSP960.CriticalQuery.Predictable
