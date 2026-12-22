module

public import Response.ERLower.QRSColourGram
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! Compact Gram without atomic or density approximations. Uniform
majorants include the fully revealed endpoint. A rank-one response
test is the only tensor assumption, and holds exactly for a product
of two signed copies of a genuine probability law difference. -/
open scoped Classical BigOperators
open Finset Real
noncomputable section
namespace Response.ERLower.QRSColour

variable {T A : Type} [TopologicalSpace T] [CompactSpace T] [Fintype A]

def pairTensor (f g : C(T,ℝ)) : C(T×T,ℝ) :=
  (f.comp ContinuousMap.fst)*(g.comp ContinuousMap.snd)

def compactDot (P : A → C(T,ℝ)) : C(T×T,ℝ) :=
  ∑ a,pairTensor (P a) (P a)

def geometricArg (K : ℝ) (p : C(T,ℝ)) : C(T×T,ℝ) :=
  K • pairTensor p p

def inverseMap (G : C(T×T,ℝ)) (hG : ∀ z,G z<1) : C(T×T,ℝ) where
  toFun z := (1-G z)⁻¹
  continuous_toFun := (continuous_const.sub G.continuous).inv₀
    (fun z => sub_ne_zero.mpr (ne_of_gt (hG z)))

def entropyChart (Z : C(T×T,ℝ)) : C(T×T,ℝ) where
  toFun z := entropyMass (1-Z z)+Z z
  continuous_toFun := (Real.continuous_mul_log.comp (continuous_const.sub Z.continuous)).add Z.continuous

def compactMixedTerm (p : C(T,ℝ)) (P : A → C(T,ℝ)) (t : ℕ) {m : ℕ} (w : Fin m → A) :=
  p^t*(∏ l,P (w l))

def compactSquareLayer (δ : C(T,ℝ) →L[ℝ] ℝ) (K : ℝ)
    (p : C(T,ℝ)) (P : A → C(T,ℝ)) (m t : ℕ) :=
  K^t*(∑ w : Fin m → A,(δ (compactMixedTerm p P t w))^2)

def rankOneLaw (δ : C(T,ℝ) →L[ℝ] ℝ) (D : C(T×T,ℝ) →L[ℝ] ℝ) :=
  ∀ f g,D (pairTensor f g)=δ f*δ g

theorem continuous_uniform_hasSum {S : Type} [TopologicalSpace S] [CompactSpace S]
    (F : ℕ → C(S,ℝ)) (f : C(S,ℝ)) (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n,0≤b n)
    (hbd : ∀ n x, ‖F n x‖≤b n) (hF : ∀ x,HasSum (fun n => F n x) (f x)) :
    HasSum F f := by
  have H : Summable F := Summable.of_norm_bounded hb (fun n => ((F n).norm_le (hb0 n)).mpr (hbd n))
  have H' : (∑' n, F n)=f := by
    ext x
    rw [← ContinuousMap.tsum_apply H]
    exact (hF x).tsum_eq
  rw [← H']
  exact H.hasSum

omit [CompactSpace T] in
theorem compact_tensor_expansion (K : ℝ) (p : C(T,ℝ)) (P : A → C(T,ℝ)) (m t : ℕ) :
    (compactDot P)^m*(geometricArg K p)^t =
      K^t • ∑ w : Fin m → A,pairTensor (compactMixedTerm p P t w) (compactMixedTerm p P t w) := by
  ext z
  simp only [compactDot,geometricArg,pairTensor,compactMixedTerm,_root_.mul_apply,
    FunLike.coe_sum,Finset.sum_apply,_root_.pow_apply,_root_.smul_apply,
    ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,
    _root_.prod_apply,smul_eq_mul]
  rw [Fintype.sum_pow,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,mul_pow,mul_pow]
  ring

theorem compact_reciprocal_series (K : ℝ) (p : C(T,ℝ)) (P : A → C(T,ℝ)) (m : ℕ)
    (r : ℝ) (hr0 : 0≤r) (hr : r<1)
    (hg : ∀ z, 0≤geometricArg K p z ∧ geometricArg K p z≤r)
    (hz : ∀ z, 0≤compactDot P z ∧ compactDot P z≤1) :
    HasSum (fun t => (compactDot P)^m*(geometricArg K p)^t)
      ((compactDot P)^m*inverseMap (geometricArg K p) (fun z => (hg z).2.trans_lt hr)) := by
  apply continuous_uniform_hasSum _ _ (fun t=> r^t)
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr0])) (fun t => pow_nonneg hr0 t)
  · intro t z
    simp only [_root_.mul_apply,_root_.pow_apply,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (pow_nonneg (hz z).1 _),abs_of_nonneg (pow_nonneg (hg z).1 _)]
    exact mul_le_of_le_one_left (pow_nonneg (hg z).1 _) (pow_le_one₀ (hz z).1 (hz z).2)
      |>.trans (pow_le_pow_left₀ (hg z).1 (hg z).2 _)
  · intro z
    simpa only [_root_.mul_apply,_root_.pow_apply,inverseMap,ContinuousMap.coe_mk] using
      (hasSum_geometric_of_abs_lt_one
        (show |geometricArg K p z|<1 by rw [abs_of_nonneg (hg z).1]; exact (hg z).2.trans_lt hr)).mul_left ((compactDot P z)^m)

theorem compact_entropy_series (Z : C(T×T,ℝ))
    (U : C(T×T,ℝ)) {w : ℝ} (hw0 : 0≤w) (hw : ∀ z,0≤U z ∧ U z≤w)
    (hZ : ∀ z,0≤Z z ∧ Z z≤1) :
    HasSum (fun j : ℕ => (1/(((j:ℝ)+1)*((j:ℝ)+2))) • (Z^(j+2)*U)) (entropyChart Z*U) := by
  have he := entropy_series (z:=1) (by norm_num) (by norm_num)
  apply continuous_uniform_hasSum _ _ (fun j=> entropyMonomial j 1*w) (he.summable.mul_right _)
    (fun j => mul_nonneg (by unfold entropyMonomial; positivity) hw0)
  · intro j z
    simp only [_root_.smul_apply,_root_.pow_apply,_root_.mul_apply,
      smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw z).1,
      abs_of_nonneg (pow_nonneg (hZ z).1 _),abs_of_nonneg (by positivity : 0≤1/(((j:ℝ)+1)*((j:ℝ)+2)))]
    have hh : Z z^(j+2)≤1 := pow_le_one₀ (hZ z).1 (hZ z).2
    have h := (mul_le_of_le_one_left (hw z).1 hh).trans (hw z).2
    unfold entropyMonomial
    rw [one_pow]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · intro z
    have h := (entropy_series (hZ z).1 (hZ z).2).mul_right (U z)
    apply h.congr_fun
    intro j
    simp only [_root_.mul_apply,_root_.pow_apply,_root_.smul_apply,smul_eq_mul,
      entropyMonomial,div_eq_mul_inv,one_mul]
    ring

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.compact_tensor_expansion
#print axioms Response.ERLower.QRSColour.compact_reciprocal_series
#print axioms Response.ERLower.QRSColour.compact_entropy_series
