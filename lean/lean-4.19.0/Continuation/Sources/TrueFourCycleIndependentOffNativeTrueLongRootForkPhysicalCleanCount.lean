module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalTapeCard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Genuine rooted wheel count after all nonprescribed repeats are removed.
Every count and power is on the exact same accepted graph. -/
theorem off_long_root_physical_clean_count
    (N l r : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x : GraphVertex G) (s : effectivePhysicalSpoke G x)
    (h C e : ℝ) (hh : 0<h) (hC : 0≤C) (K : ℕ)
    (hMin : 2≤l+r) (hLong : 2*K≤l+r+1) :
    let P := effectivePhysicalLink G x h
    let d := (Fintype.card (effectivePhysicalSpoke G x):ℝ)
    (∀ j,0<j→j≤l+r+1→∀ u v,(P^j) u v≤C/h) →
    (∀ j,K≤j→j≤l+r+1→∀ u v,(P^j) u v≤C/d) →
    |d*(P^(l+r+1)) s s-1|≤e →
    |((offLongRootOrientedFibre N l r G x.val (offLongRootSpokeName s)).card:ℝ)/h^(l+r)-h/d|≤
      h/d*(e+((l+r+1:ℕ):ℝ)^2*C^2/h) := by
  intro P d hEntry hMixed hRel
  let := effective_physical_spoke_nonempty G x
  have hd : 0<d := by
    change (0:ℝ)<(Fintype.card (effectivePhysicalSpoke G x):ℝ)
    exact_mod_cast Fintype.card_pos (α:=effectivePhysicalSpoke G x)
  let A (u v : effectivePhysicalSpoke G x) := edge (offLongRootSpokeName u) (offLongRootSpokeName v)∈G.toFinset
  have hP (u v : effectivePhysicalSpoke G x) : P u v=if A u v then h⁻¹ else 0 :=
    off_long_root_physical_link_indicator N G x hG h u v
  have hNon (u v : effectivePhysicalSpoke G x) : 0≤P u v := by
    rw [hP]; split
    · exact inv_nonneg.mpr hh.le
    · exact le_rfl
  rw [off_long_root_physical_wheel_tape_card N l r G hG x s hMin]
  have hModel (u v : effectivePhysicalSpoke G x) :
      P u v=@ite ℝ (A u v) (Classical.propDecidable (A u v)) h⁻¹ 0 := by
    rw [hP]
    by_cases hm : A u v
    · simp only [ite_eq_left hm]
    · simp only [ite_eq_right hm]
  exact off_long_root_native_clean_count_from_link A P h d C e hh hd hC hModel (l+r) K s hLong
    (off_long_root_link_pow_nonneg P hNon) hEntry hMixed hRel

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
