module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedFiniteSum
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCfgLaw
public import TrueFourCycleEffectiveSignedResourceProxyPathPassiveSeedConstant
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The literal induced physical fibre in one orientation of the
actual seed. It is smaller than an unrestricted word fibre. -/
abbrev EffectiveProxyOccupiedWordFibre {g : Graph} {D : ℝ} (k : ℕ)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) :=
  {p : Fin (k+3)↪effectivePhysicalSpoke g u //
    p 0=x ∧ p (Fin.last (k+2))=y ∧
    (∀ j : Fin (k+2),effectivePhysicalLink g u D (p j.castSucc) (p j.succ)≠0) ∧
    effectivePhysicalLink g u D (p (Fin.last (k+2))) (p 0)≠0 ∧
    let zs := effectiveProxyStarRecover g u hSort p
    within (conePathVertices u.val zs) g.toFinset⊆conePathCore u.val zs}

/-- First sum all actual common-law scores having the same oriented
seed. The per-cone rebase errors may be added in absolute value;
the main signed summand is grouped before absolute values. -/
theorem effective_proxy_native_seed_fibre_rebase_fold
    {N q k : ℕ} {g : Graph} {D : ℝ} {T : Offer} (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    (hk : 3≤k+2) (hDepth : k+2≤2*q)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hx : x.val.val∈faceEdges T) (hy : y.val.val∈faceEdges T)
    (hNe : x.val.val≠y.val.val)
    (A : (Fin (k+3)↪ℕ)→ℝ)
    (B E : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort→ℝ)
    (passive : ℝ)
    (hErr : ∀ p,|A (effectiveProxyStarRecover g u hSort p.val)-passive*B p|≤E p) :
    |(∑ xs∈nativeBoundedConeWords N (k+2),
      if (OwnedMarkedCore.cone u.val (k+2) xs).valid T g x.val.val ∧
        coneSpoke u.val xs (Fin.last (k+2))=y.val.val then A xs else 0)-
      passive*(∑ p,B p)|≤∑ p,E p := by
  rw [←effective_proxy_occupied_finite_word_sum hD hSort hBound hk hDepth u x y T hx hy hNe A,
    mul_sum,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _=>hErr p)

#print axioms effective_proxy_native_seed_fibre_rebase_fold
end
end JSP960.TrueFourCycle
