module

public import CriticalQueryTrueResidualForestNativeCoreExplicitError
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_hole_catalog_size_weight_upper (G : SimpleGraph V) (K : Finset ℕ) (M : ℕ)
    (hM : ∀ l∈K,l≤M)
    (q nu T : ℝ) (hq : 0≤q) (hν : 0≤nu) (hν1 : nu<1) (hT : 0≤T)
    (hTrace : ∀ m≥2,q^(m+1)*forestWalkTrace univ (forestAdjMatrix G) (m+1)≤T*nu^(m+1)) :
    ∑ F∈forestCoreCatalogLengths G K,(F.card:ℝ)^2*q^F.card ≤ T/(1-nu)^2 := by
  classical
  apply forest_core_size_weighted_intensity_upper G _ _ M _ q nu T hq hν hν1 hT hTrace
  · intro F hF
    obtain ⟨m,hm,e,hA,_,he⟩ := (mem_filter.mp hF).2.2
    exact ⟨m,hm,e,e.injective,hA,he⟩
  · intro F hF
    exact hM _ (mem_filter.mp hF).2.1

theorem forest_core_tuned_deviation (N k : ℕ) (hN : 0<N) (x : ℝ)
    (hx : 0≤x) (hx₁ : x≤1) :
    let qLo := (k:ℝ)/(N:ℝ)*(1-x)
    let qHi := (k:ℝ)/(N:ℝ)*(1+x)
    let t := x/4
    (N:ℝ)*qLo*t^2-t*((k:ℝ)-(N:ℝ)*qLo)≤ -(k:ℝ)*x^2/8 ∧
    (N:ℝ)*qHi*t^2-t*((N:ℝ)*qHi-(k:ℝ))≤ -(k:ℝ)*x^2/8 := by
  have hN' : (N:ℝ)≠0 := by positivity
  have hK : (0:ℝ)≤k := by positivity
  have hX : 0≤(k:ℝ)*x^2 := mul_nonneg hK (sq_nonneg _)
  have h1 : 0≤(k:ℝ)*x^2*(1-x) := mul_nonneg hX (sub_nonneg.mpr hx₁)
  have h2 : 0≤(k:ℝ)*x^3 := mul_nonneg hK (pow_nonneg hx _)
  dsimp only
  have hn (s : ℝ) : (N:ℝ)*((k:ℝ)/(N:ℝ)*s)=(k:ℝ)*s := by field_simp
  rw [hn,hn]
  constructor
  · nlinarith only [hX,h2]
  · nlinarith only [h1]

theorem forest_slice_core_from_tuned_iid (G : SimpleGraph V) (K : Finset ℕ)
    (k : ℕ) (hk : k≤Fintype.card V) (hN : 0<Fintype.card V)
    (x μ a b : ℝ) (hx : 0≤x) (hx₁ : x≤1)
    (qLo qHi : ℝ)
    (heLo : qLo=(k:ℝ)/(Fintype.card V:ℝ)*(1-x))
    (heHi : qHi=(k:ℝ)/(Fintype.card V:ℝ)*(1+x))
    (hLo : 0≤qLo) (hLo₁ : qLo≤1) (hHi : 0≤qHi) (hHi₁ : qHi≤1)
    (hlo : Real.exp (-μ-a)≤eventProb (bitField qHi hHi hHi₁)
      (avoids (fun F=>allPresent F) (forestCoreCatalogLengths G K)))
    (hhi : eventProb (bitField qLo hLo hLo₁)
      (avoids (fun F=>allPresent F) (forestCoreCatalogLengths G K))≤Real.exp (-μ+b)) :
    let P := sliceMean (univ:Finset V) k (forestSliceNoCore (forestCoreCatalogLengths G K))
    let δ := Real.exp (μ-(k:ℝ)*x^2/8)
    Real.exp (-a)-δ ≤ Real.exp μ*P ∧ Real.exp μ*P ≤ Real.exp b+δ := by
  have ht : 0≤x/4 := by linarith only [hx]
  have ht₁ : x/4≤1 := by linarith only [hx₁]
  have H := forest_exact_core_absence_normalized G K k hk qLo qHi (x/4) (x/4) μ a b
    hLo hLo₁ hHi hHi₁ ht ht₁ ht ht₁ hlo hhi
  have h := forest_core_tuned_deviation (Fintype.card V) k hN x hx hx₁
  dsimp only at H h ⊢
  rw [←heLo,←heHi] at h
  have eLo : Real.exp (μ+(Fintype.card V:ℝ)*qLo*(x/4)^2-(x/4)*((k:ℝ)-(Fintype.card V:ℝ)*qLo))≤
      Real.exp (μ-(k:ℝ)*x^2/8) := Real.exp_le_exp.mpr (by linarith only [h.1])
  have eHi : Real.exp (μ+(Fintype.card V:ℝ)*qHi*(x/4)^2-(x/4)*((Fintype.card V:ℝ)*qHi-(k:ℝ)))≤
      Real.exp (μ-(k:ℝ)*x^2/8) := Real.exp_le_exp.mpr (by linarith only [h.2])
  exact ⟨(sub_le_sub_left eHi _).trans H.1,H.2.trans (add_le_add_right eLo _)⟩

#print axioms forest_slice_core_from_tuned_iid
#print axioms forest_hole_catalog_size_weight_upper
#print axioms forest_core_tuned_deviation
end
end JSP960.CriticalQuery.FixedSample
