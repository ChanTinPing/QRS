module

public import TrueFourCycleEffectiveRelativeCoreCatalogueQuotient
public import TrueFourCycleEffectiveRelativeCoreHitPhase
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped Classical Interval BigOperators
noncomputable section
variable {E T : Type*} [DecidableEq T]

set_option maxHeartbeats 1500000 in
theorem effective_core_kept_parent_hit (C D : Catalog (E:=E) (T:=T))
    (J J' : E→T→ℝ→ℝ) (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J') (e : E) (a : T) {h U x y : ℝ}
    (hh : 0<h) (hU : 0≤U) (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1)
    (hT : effectiveLinkPhysicalTime h U∈Set.Icc 0 1)
    (hL : D.left e a=C.left e a) (hR : D.right e a=C.right e a)
    (hOm : ∀ f : E, f=C.left e a ∨ f=C.right e a →
      ∀ v∈Icc 0 U, let t := effectiveLinkPhysicalTime h v
      C.omit J f a t≠0 ∧ |C.omit J f a t|≤4*Real.exp (-v) ∧
      |effectiveCoreRootRatio C D J J' f t|≤x ∧
      |effectiveCoreOmittedRatio C D J J' f a t-effectiveCoreRootRatio C D J J' f t|≤y) :
    |J' e a (effectiveLinkPhysicalTime h U)-J e a (effectiveLinkPhysicalTime h U)|≤
      (48*U/h)*(x+y) := by
  let l := C.left e a
  let r := C.right e a
  let F := fun t=>D.omit J' l a t*D.omit J' r a t-C.omit J l a t*C.omit J r a t
  have hCont (c : Catalog (E:=E) (T:=T)) (K : E→T→ℝ→ℝ)
      (hK : ∀ e a,Continuous (K e a)) (f : E) : Continuous (c.omit K f a) := by
    unfold Catalog.omit
    exact continuous_finsetProd _ fun q _=>continuous_const.sub (hK f q)
  have hF : Continuous F :=
    ((hCont D J' hJ' l).mul (hCont D J' hJ' r)).sub ((hCont C J hJ l).mul (hCont C J hJ r))
  have hBound (v : ℝ) (hv : v∈Icc 0 U) :
      |F (effectiveLinkPhysicalTime h v)|≤48*(Real.exp (-v))^2*(x+y) := by
    let t := effectiveLinkPhysicalTime h v
    obtain ⟨hl,hlB,hlX,hlY⟩ := hOm l (Or.inl rfl) v hv
    obtain ⟨hr,hrB,hrX,hrY⟩ := hOm r (Or.inr rfl) v hv
    let Z := fun f=>effectiveCoreOmittedRatio C D J J' f a t
    have hRep (f : E) (hf : C.omit J f a t≠0) :
        D.omit J' f a t=C.omit J f a t*(1+Z f) := by
      dsimp only [Z,effectiveCoreOmittedRatio]
      field_simp [hf]
      ring
    have hAlg : F t=(C.omit J l a t*C.omit J r a t)*((1+Z l)*(1+Z r)-1) := by
      unfold F
      rw [hRep l hl,hRep r hr]
      ring
    change |F t|≤_
    rw [hAlg,abs_mul,abs_mul]
    have hP := effective_core_sibling_product_discrepancy hx hy hxy hlX hrX hlY hrY
    calc
      _ ≤ (4*Real.exp (-v))*(4*Real.exp (-v))*(3*(x+y)) := by
        exact mul_le_mul (mul_le_mul hlB hrB (abs_nonneg _) (by positivity))
          hP (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h := effective_core_hit_time_integral hh hU F (fun _=>x+y) hF continuous_const hBound
  rw [hc e a _ hT,hd e a _ hT,hL,hR,←intervalIntegral.integral_sub
    (f := fun t => D.omit J' (C.left e a) a t * D.omit J' (C.right e a) a t)
    (g := fun t => C.omit J (C.left e a) a t * C.omit J (C.right e a) a t)
    (((hCont D J' hJ' l).mul (hCont D J' hJ' r)).intervalIntegrable _ _)
    (((hCont C J hJ l).mul (hCont C J hJ r)).intervalIntegrable _ _)]
  exact h.trans_eq (by simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]; ring)

#print axioms effective_core_kept_parent_hit
end
end JSP960.TrueFourCycle
