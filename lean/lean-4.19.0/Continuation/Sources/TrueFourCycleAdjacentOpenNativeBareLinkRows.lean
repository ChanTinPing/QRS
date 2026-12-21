module

-- Source only. Low import seam for the actual direct bare rows.
-- The proof is identical to the isolated occupied row theorem, but
-- does not pull the occupied long-cell covariance dependency.
public import TrueFourCycleNativeTerminalEndpoint
public import TrueFourCycleEffectivePhysicalLinkRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators
noncomputable section

/-- Actual physical link rows, not the weighted generator rows.
Proving the cap by an integer floor does not introduce an additive
1 at every move. -/
theorem adjacent_open_native_endpoint_bare_link_rows
    {n : ℕ} {a : ℝ} {g : Graph} {all : Finset Offer}
    (hn : 1≤n) (ha : 0<a) (hg : NativeTerminalEndpoint n a all g)
    (hD : 0<lowerCommonD n) :
    ∀ u : GraphVertex g,∀ x,∑ y,effectivePhysicalLink g u (lowerCommonD n) x y≤2 := by
  classical
  let D := lowerCommonD n
  let T := liveProposals all g
  have hw : ∀ t∈T,Eligible g t := fun _ ht=>(mem_filter.mp ht).2
  have hPool : ∀ t,Eligible g t→t∈T := fun t ht=>mem_filter.mpr ⟨hg.covers t ht,ht⟩
  have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hg.canonical e (List.mem_toFinset.mp he)
  let Δ := ⌊2*D⌋₊
  have hΔ : ∀ e∈g.toFinset,(edgeHitChoices T e).card≤Δ := by
    intro e he
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hL := (abs_le.mp (hg.live e he)).2
    have hN : (1:ℝ)≤n := by exact_mod_cast hn
    have hA : (n:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    linarith only [hL,mul_le_mul_of_nonneg_right hA hD.le]
  intro u x
  have h := (effective_physical_link_rows g T hw hPool hSort hg.bounded hΔ D hD.le u).1 x
  exact h.trans (show (Δ:ℝ)*D⁻¹≤2 from
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0≤2*D)) (inv_nonneg.mpr hD.le)).trans_eq
      (by rw [mul_assoc,mul_inv_cancel₀ (show D≠0 from hD.ne'),mul_one]))


#print axioms adjacent_open_native_endpoint_bare_link_rows
end
end JSP960.TrueFourCycle
