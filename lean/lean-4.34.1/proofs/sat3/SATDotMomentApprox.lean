module

public import Response.SAT.Op
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Topology.Order.MonotoneConvergence
@[expose] public section

/-! Nonnegative finite-feature approximants to the physical square-root
Gram, avoiding a fractional-power expansion at a hard posterior. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Response.SAT
open Real Finset Filter
open scoped Topology

def FiniteGram (K : Input → Input → ℝ) : Prop :=
  ∃ J : Type, ∃ inst : Fintype J, ∃ f : J → C(Input,ℝ),
    ∀ u v, K u v = (@Finset.univ J inst).sum fun j => f j u*f j v

theorem finite_gram_rank_one (f : C(Input,ℝ)) :
    FiniteGram fun u v => f u*f v := by
  refine ⟨Unit, inferInstance, fun _ => f, ?_⟩
  simp

theorem finite_gram_const {c : ℝ} (h : 0 ≤ c) : FiniteGram (fun _ _ => c) := by
  simpa [← pow_two,sq_sqrt h] using
    (finite_gram_rank_one (ContinuousMap.const Input (√c)))

theorem FiniteGram.add {P Q : Input → Input → ℝ}
    (hP : FiniteGram P) (hQ : FiniteGram Q) :
    FiniteGram (fun u v => P u v+Q u v) := by
  obtain ⟨I,hI,f,hf⟩ := hP
  obtain ⟨J,hJ,g,hg⟩ := hQ
  let _ : Fintype I := hI
  let _ : Fintype J := hJ
  refine ⟨I⊕J,inferInstance,Sum.elim f g,?_⟩
  intro u v
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,hf,hg]

theorem FiniteGram.mul {P Q : Input → Input → ℝ}
    (hP : FiniteGram P) (hQ : FiniteGram Q) :
    FiniteGram (fun u v => P u v*Q u v) := by
  obtain ⟨I,hI,f,hf⟩ := hP
  obtain ⟨J,hJ,g,hg⟩ := hQ
  let _ : Fintype I := hI
  let _ : Fintype J := hJ
  refine ⟨I×J,inferInstance,fun p => f p.1*g p.2,?_⟩
  intro u v
  change P u v*Q u v = _
  rw [hf,hg,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_apply]
  ring

theorem FiniteGram.pow {P : Input → Input → ℝ} (hP : FiniteGram P) (n : ℕ) :
    FiniteGram (fun u v => (P u v)^n) := by
  induction n with
  | zero => simpa using finite_gram_const (c:=1) zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hP

theorem FiniteGram.geom {P : Input → Input → ℝ} (hP : FiniteGram P) (n : ℕ) :
    FiniteGram (fun u v => ∑ i ∈ range n,(P u v)^i) := by
  induction n with
  | zero => simpa using finite_gram_const (c:=0) le_rfl
  | succ n ih => simpa only [sum_range_succ] using ih.add (hP.pow n)

def softIter (z : ℝ) : ℕ → ℝ
 | 0 => 0
 | n+1 => (z+(softIter z n)^2)/2

def softRoot (z : ℝ) := 1-√(1-z)

theorem softRoot_nn {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    softRoot z ∈ Set.Icc (0:ℝ) 1 := by
  unfold softRoot
  exact ⟨sub_nonneg.mpr (sqrt_le_one.mpr (by linarith [hz.1])),sub_le_self _ (sqrt_nonneg _)⟩

theorem softRoot_fixed {z : ℝ} (hz : z ≤ 1) :
    (z+(softRoot z)^2)/2 = softRoot z := by
  unfold softRoot
  nlinarith only [sq_sqrt (sub_nonneg.mpr hz)]

theorem softIter_bdd {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    softIter z n ∈ Set.Icc (0:ℝ) (softRoot z) := by
  induction n with
  | zero => exact ⟨le_rfl,(softRoot_nn hz).1⟩
  | succ n ih =>
    refine ⟨div_nonneg (add_nonneg hz.1 (sq_nonneg _)) (by norm_num),?_⟩
    have e := pow_le_pow_left₀ ih.1 ih.2 2
    have h := softRoot_fixed hz.2
    change (z+(softIter z n)^2)/2 ≤ softRoot z
    linarith only [h,e]

theorem softIter_mono {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : Monotone (softIter z) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (softIter_bdd hz 1).1
  | succ n ih =>
    have hh := pow_le_pow_left₀ (softIter_bdd hz n).1 ih 2
    change (z+(softIter z n)^2)/2 ≤(z+(softIter z (n+1))^2)/2
    linarith only [hh]

theorem softIter_limit {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (softIter z) atTop (𝓝 (softRoot z)) := by
  let r : ℝ := ⨆ n, softIter z n
  have hb : BddAbove (Set.range (softIter z)) :=
    ⟨softRoot z, fun _ ⟨n,hn⟩ => hn ▸ (softIter_bdd hz n).2⟩
  have h : Tendsto (softIter z) atTop (𝓝 r) := tendsto_atTop_ciSup (softIter_mono hz) hb
  have h' : Tendsto (fun n => softIter z (n+1)) atTop (𝓝 r) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun n => softIter z (n+1)) atTop (𝓝 ((z+r^2)/2)) :=
    (tendsto_const_nhds.add (h.pow 2)).div_const 2
  have he := tendsto_nhds_unique h' hh
  have hr : r ≤ 1 :=
    (ciSup_le fun n => (softIter_bdd hz n).2).trans (softRoot_nn hz).2
  have hr₂ : (1-r)^2 = 1-z := by nlinarith only [he]
  have hR : √(1-z) = 1-r := by rw [← hr₂,sqrt_sq (sub_nonneg.mpr hr)]
  exact (show r = softRoot z by unfold softRoot; rw [hR]; ring) ▸ h

theorem finite_gram_softIter (f : C(Input,ℝ)) (n : ℕ) :
    FiniteGram (fun u v => softIter (f u*f v) n) := by
  induction n with
  | zero => simpa only [softIter] using finite_gram_const (c:=0) le_rfl
  | succ n ih =>
    simpa only [softIter, div_eq_mul_inv] using
      (((finite_gram_rank_one f).add (ih.pow 2)).mul
        (finite_gram_const (c := (2:ℝ)⁻¹) (by positivity)))

def kernelApprox (n : ℕ) (u v : Input) :=
  (softIter (u.2.val*v.2.val) n)^2/2 *
    (∑ i ∈ range n,(softIter (u.1.val*v.1.val) n)^i)

theorem kernelApprox_finite (n : ℕ) : FiniteGram (kernelApprox n) := by
  let x : C(Input,ℝ) := ⟨fun u => u.1.val, by fun_prop⟩
  let p : C(Input,ℝ) := ⟨fun u => u.2.val, by fun_prop⟩
  change FiniteGram (fun u v => (softIter (p u*p v) n)^2/2 *
    (∑ i ∈ range n,(softIter (x u*x v) n)^i))
  simpa only [div_eq_mul_inv] using
    (((finite_gram_softIter p n).pow 2).mul
      (finite_gram_const (c := (2:ℝ)⁻¹) (by positivity))).mul
        ((finite_gram_softIter x n).geom n)

private theorem geom_sum_atMost {x : ℝ} (h : x < 1) (n : ℕ) :
    (∑ i ∈ range n,x^i) = (1-x^n)/(1-x) := by
  rw [geom_sum_eq h.ne n]
  have h₁ : x-1 ≠ 0 := sub_ne_zero.mpr h.ne
  have h₂ : 1-x ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp; ring

theorem softGeometric_le {w : ℝ} (hw : w ∈ Set.Ico (0:ℝ) 1) (n : ℕ) :
    (∑ i ∈ range n,(softIter w n)^i) ≤ (√(1-w))⁻¹ := by
  have hroot : softRoot w < 1 := by
    unfold softRoot
    linarith only [sqrt_pos.mpr (sub_pos.mpr hw.2)]
  have hi := softIter_bdd ⟨hw.1,hw.2.le⟩ n
  rw [geom_sum_atMost (hi.2.trans_lt hroot),← one_div]
  apply div_le_div₀ zero_le_one
  · linarith only [pow_nonneg hi.1 n]
  · exact sqrt_pos.mpr (sub_pos.mpr hw.2)
  · unfold softRoot at hi
    linarith only [hi.2]

theorem softGeometric_limit {w : ℝ} (hw : w ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => ∑ i ∈ range n,(softIter w n)^i)
      atTop (𝓝 (√(1-w))⁻¹) := by
  have hroot : softRoot w < 1 := by
    unfold softRoot
    linarith only [sqrt_pos.mpr (sub_pos.mpr hw.2)]
  have hp : Tendsto (fun n => (softIter w n)^n) atTop (𝓝 0) :=
    squeeze_zero (fun n => pow_nonneg (softIter_bdd ⟨hw.1,hw.2.le⟩ n).1 _)
      (fun n => pow_le_pow_left₀ (softIter_bdd ⟨hw.1,hw.2.le⟩ n).1
        (softIter_bdd ⟨hw.1,hw.2.le⟩ n).2 n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (softRoot_nn ⟨hw.1,hw.2.le⟩).1 hroot)
  have hr : 1-softRoot w ≠ 0 := (sub_pos.mpr hroot).ne'
  have H := (tendsto_const_nhds (x:=1)).sub hp |>.div
    ((tendsto_const_nhds (x:=1)).sub (softIter_limit ⟨hw.1,hw.2.le⟩)) hr
  have he (n : ℕ) : (∑ i ∈ range n,(softIter w n)^i) =
      (1-(softIter w n)^n)/(1-softIter w n) := by
    exact geom_sum_atMost ((softIter_bdd ⟨hw.1,hw.2.le⟩ n).2.trans_lt hroot) n
  change Tendsto (fun n => (1-(softIter w n)^n)/(1-softIter w n)) atTop
    (𝓝 ((1-0)/(1-softRoot w))) at H
  simp_rw [he]
  simpa only [softRoot,sub_sub_cancel,sub_zero,one_div] using H

#print axioms softIter_limit
#print axioms softGeometric_limit
#print axioms kernelApprox_finite
end Response.SATSign.DotMoment
