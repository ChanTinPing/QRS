module

public import CriticalQueryActualLateNativeTunedAdjacency
@[expose] public section

/-! Compare mixtures over the same literal terminal-deletion rank.
This only averages the remaining stochastic inputs; it does not
supply either the degree-energy or late-hole estimate. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization JSP960.CodegreeMomentAssembly
open scoped Topology
noncomputable section

def nativeFiniteOutcomeLaw {X : Type*} [Fintype X] [DecidableEq X]
    (P : OutcomeLaw X) : FiniteLaw X where
  mass x := if x∈P.outcomes then P.weight x else 0
  nonneg x := by
    split
    next h => exact P.weight_nonneg x h
    next => exact le_rfl
  total := by
    change (∑ x,if x∈P.outcomes then P.weight x else 0)=1
    rw [←Finset.sum_filter,show univ.filter (fun x=>x∈P.outcomes)=P.outcomes by ext; simp]
    exact P.total

theorem native_finite_outcome_probability {X : Type*} [Fintype X] [DecidableEq X]
    (P : OutcomeLaw X) (b : X→Bool) :
    pathMean (nativeFiniteOutcomeLaw P) (fun x=>bit (b x))=prob P b := by
  unfold pathMean prob
  simp only [nativeFiniteOutcomeLaw,ite_mul,zero_mul]
  rw [←Finset.sum_filter,show univ.filter (fun x=>x∈P.outcomes)=P.outcomes by ext; simp]

theorem native_halfMassL1_unit {Y : Type*} [Fintype Y] (P Q : FiniteLaw Y) :
    halfMassL1 P Q≤1 := by
  have h := sum_le_sum (s:=(univ : Finset Y)) (fun x _=>
    (abs_sub (P.mass x) (Q.mass x)).trans_eq
      (by rw [abs_of_nonneg (P.nonneg x),abs_of_nonneg (Q.nonneg x)]))
  rw [sum_add_distrib,P.total,Q.total] at h
  unfold halfMassL1
  linarith only [h]

theorem native_common_outer_risk {X A : Type*}
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (P : OutcomeLaw X) (A₀ B₀ : X→FiniteLaw A) (bad : X→Bool) (e : X→ℝ) (δ : ℝ)
    (he : ∀ x,0≤e x) (hδ : 0≤δ)
    (h : ∀ x,bad x=false → EventTVBound (A₀ x).mass (B₀ x).mass (e x+δ)) :
    EventTVBound
      (applyFiniteRandomKernel (nativeFiniteOutcomeLaw P) A₀).mass
      (applyFiniteRandomKernel (nativeFiniteOutcomeLaw P) B₀).mass
      (prob P bad + pathMean (nativeFiniteOutcomeLaw P) e + δ) := by
  let Q := nativeFiniteOutcomeLaw P
  have hh (x : X) : halfMassL1 (A₀ x) (B₀ x)≤bit (bad x)+e x+δ := by
    cases hx : bad x with
    | false => simpa only [hx,bit,Bool.false_eq_true,if_false,zero_add] using
        (halfMassL1_le_of_EventTV (A₀ x) (B₀ x) (e x+δ) (h x hx))
    | true =>
      exact (native_halfMassL1_unit _ _).trans (by simp only [hx,bit,if_true]; linarith only [he x,hδ])
  have hM : pathMean Q (fun x=>halfMassL1 (A₀ x) (B₀ x))≤
      prob P bad + pathMean Q e + δ := by
    have hN : pathMean Q (fun x=>halfMassL1 (A₀ x) (B₀ x))≤
        pathMean Q (fun x=>bit (bad x)+e x+δ) := by
      unfold pathMean
      exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hh x) (Q.nonneg x))
    convert hN using 1
    symm
    change pathMean Q (fun x=>bit (bad x)+e x+δ)=_
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,Q.total,one_mul]
    rw [←pathMean,native_finite_outcome_probability P bad]
  have hJ := halfMassL1_join Q Q A₀ B₀
  have hz : halfMassL1 Q Q=0 := by simp [halfMassL1]
  rw [hz,zero_add] at hJ
  intro F
  apply (eventTV_of_halfMassL1 _ _ F).trans
  exact (halfMassL1_mapLaw_contraction _ _ Prod.snd).trans (hJ.trans hM)

#print axioms native_finite_outcome_probability
#print axioms native_common_outer_risk
end
end JSP960.CriticalQuery.FixedSample
