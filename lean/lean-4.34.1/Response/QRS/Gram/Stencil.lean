module

public import Response.QRS.Gram.Probe
public import Mathlib.LinearAlgebra.Vandermonde
@[expose] public section

/-!
# Extract a diagonal test by ordinary finite differences

A stencil is normalized by its first nonzero moment. The proof below
uses the Vandermonde inverse to obtain the usual nodes 0, ..., n. Its
product stencil evaluates a scalar series in the product of two nodes.
-/

noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology

variable {ι : Type} [Fintype ι] {u c : ι → ℝ} {n : ℕ}

def moment (u c : ι → ℝ) (n : ℕ) := ∑ i, c i * (u i)^n

structure Stencil (u c : ι → ℝ) (n : ℕ) : Prop where
  kill : ∀ j < n, moment u c j = 0
  hit : moment u c n = 1

theorem stencil (n : ℕ) : ∃ c, Stencil (fun i : Fin (n+1) => (i.val : ℝ)) c n := by
  let v := fun i : Fin (n+1) => (i.val : ℝ)
  let W := vandermonde v
  have hW : W.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (by
    intro i j h
    unfold v at h
    exact Fin.ext (by exact_mod_cast h : i.val = j.val))
  let k : Fin (n+1) := Fin.last n
  have e (j : Fin (n+1)) : moment v (W⁻¹ k) j.val = if k=j then 1 else 0 := by
    calc
      _ = (W⁻¹ * W) k j := by simp only [moment,W,Matrix.mul_apply,vandermonde_apply]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW),Matrix.one_apply]
  refine ⟨W⁻¹ k,?_,?_⟩
  · intro j hj
    exact (e ⟨j,by omega⟩).trans (ite_eq_right (by
      intro he
      have hi := congrArg Fin.val he
      simp only [k,Fin.val_last] at hi
      omega))
  · exact (e k).trans (ite_eq_left rfl)

theorem Stencil.drop (h : Stencil u c n) {j : ℕ} (hj : j ≤ n) :
    Stencil u (fun i => c i * u i^j) (n-j) := by
  have e (k : ℕ) : moment u (fun i => c i * u i^j) k = moment u c (j+k) := by
    simp only [moment,pow_add,mul_assoc]
  exact ⟨fun k hk => (e k).trans (h.kill _ (by omega)),by rw [e,Nat.add_sub_of_le hj,h.hit]⟩

theorem Stencil.square (h : Stencil u c n) :
    Stencil (fun i : ι × ι => u i.1 * u i.2) (fun i => c i.1 * c i.2) n := by
  have e (k : ℕ) : moment (fun i : ι × ι => u i.1 * u i.2) (fun i => c i.1 * c i.2) k =
      (moment u c k)^2 := by
    simp only [moment,Fintype.sum_prod_type,sq,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_pow]; ring
  exact ⟨fun j hj => by rw [e,h.kill j hj,zero_pow (by decide : 2 ≠ 0)],by rw [e,h.hit,one_pow]⟩

/-- Coefficient extraction for a scalar real power series after the
lower coefficients vanish. -/
theorem leading {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k => a k*z^k) (f z))
    (hk : ∀ k < n, a k = 0) :
    Tendsto (fun z => f z / z^n) (𝓝[≠] 0) (𝓝 (a n)) := by
  obtain ⟨ε,hε,hmem⟩ := Metric.mem_nhds_iff.mp hf
  let r := ε/2
  have hr : 0 < r := by unfold r; linarith
  have hsum : HasSum (fun k => a k*r^k) (f r) := hmem (show r ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr]
    unfold r
    linarith)
  let b := fun k : ℕ => ‖a (k+n)*r^k‖
  have hb : Summable b := by
    have hx := (summable_nat_add_iff n).mpr hsum.summable
    have hy := hx.mul_right ((r^n)⁻¹)
    have hs : Summable (fun k => a (k+n)*r^k) := by
      convert hy using 1
      funext i
      rw [pow_add]
      field_simp
    exact hs.norm
  let L := fun z : ℝ => ∑' k, a (k+n)*z^k
  have hc : ContinuousOn L (Metric.closedBall 0 r) := by
    apply continuousOn_tsum (u:=b) (f:=fun k z => a (k+n)*z^k) (fun _ => by fun_prop) hb
    intro k z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    unfold b
    simp only [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_abs_self r)) _) (norm_nonneg _)
  have h0 : L 0 = a n := by
    unfold L
    rw [tsum_eq_single 0 (fun k h => by rw [zero_pow h,mul_zero])]
    simp
  have ht := (hc.continuousAt (Metric.closedBall_mem_nhds _ hr)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={0}ᶜ))
  rw [h0] at ht
  apply ht.congr'
  have hne : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne, hf.filter_mono nhdsWithin_le_nhds] with z hz hs
  have ht' := (hasSum_nat_add_iff' n).mpr hs
  rw [sum_eq_zero (fun k h => by rw [hk k (mem_range.mp h),zero_mul]),sub_zero] at ht'
  have H := ht'.mul_right ((z^n)⁻¹)
  rw [div_eq_mul_inv]
  exact (H.congr_fun (g:=fun k => a (k+n)*z^k) (fun k => by rw [pow_add]; field_simp)).tsum_eq

theorem Stencil.extract (h : Stencil u c n) {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k => a k*z^k) (f z)) :
    Tendsto (fun z => (∑ i, c i * f (u i*z))/z^n) (𝓝[≠] 0) (𝓝 (a n)) := by
  have hh : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ i, HasSum (fun k => a k*(u i*z)^k) (f (u i*z)) := by
    rw [eventually_all]
    intro i
    exact (show Tendsto (fun z => u i*z) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).const_mul (u i)).eventually hf
  have hh' : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k => (a k*moment u c k)*z^k)
      (∑ i, c i*f (u i*z)) := by
    filter_upwards [hh] with z hz
    apply (hasSum_sum (s:=univ) (fun i _ => (hz i).mul_left (c i))).congr_fun
    intro k
    simp only [moment,mul_pow,mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have H := leading (n:=n) hh' (fun k hk => by rw [h.kill k hk,mul_zero])
  simpa only [h.hit,mul_one] using H

theorem Stencil.extract_shift (h : Stencil u c n) {f : ℝ → ℝ} {a : ℕ → ℝ}
    {j : ℕ} (hj : j ≤ n)
    (hf : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k => a k*z^k) (f z)) :
    Tendsto (fun z => (∑ i, c i * ((u i*z)^j * f (u i*z)))/z^n)
      (𝓝[≠] 0) (𝓝 (a (n-j))) := by
  apply ((h.drop hj).extract hf).congr'
  have hne : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne] with z hz
  rw [show z^n=z^j*z^(n-j) by rw [←pow_add,Nat.add_sub_of_le hj]]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simp only [sum_mul,mul_pow]
  exact sum_congr rfl fun i _ => by ring

theorem Stencil.feature {d m : ℕ} (h : Stencil u c (d+m)) (a : ℝ)
    {j : ℕ} (hj : j ≤ m) :
    Tendsto (fun z => (∑ i, c i * ((u i*z)^(d+j) / (1+a*(u i*z))^(j+1))) / z^(d+m))
      (𝓝[≠] 0) (𝓝 ((m.choose j : ℝ) * (-a)^(m-j))) := by
  let f := fun z : ℝ => 1/(1+a*z)^(j+1)
  let b := fun k : ℕ => ((k+j).choose j : ℝ)*(-a)^k
  have ht : Tendsto (fun z : ℝ => -a*z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).const_mul (-a)
  have hf : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun k => b k*z^k) (f z) := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with z hz
    rw [dist_zero_right] at hz
    have hh := hasSum_choose_mul_geometric_of_norm_lt_one j hz
    rw [neg_mul,sub_neg_eq_add] at hh
    apply hh.congr_fun
    intro i
    rw [←neg_mul,mul_pow,←mul_assoc]
  have he := h.extract_shift (Nat.add_le_add_left hj d) hf
  simpa only [b,f,Nat.add_sub_add_left,Nat.sub_add_cancel hj,←mul_div_assoc,mul_one] using he

end Response.QRS.Gram.Probe
#print axioms Response.QRS.Gram.Probe.stencil
#print axioms Response.QRS.Gram.Probe.Stencil.feature
