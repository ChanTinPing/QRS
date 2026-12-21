module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalCleanCount
public import TrueFourCycleLongInjectiveActualLinkWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The near-flat scale can be the common Np, not the true star card:
the finite collision inequality uses only a positive mass scale. -/
theorem off_long_root_physical_nominal_clean_count
    (N l r : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x : GraphVertex G) (s : effectivePhysicalSpoke G x)
    (h d C e : ℝ) (hh : 0<h) (hd : 0<d) (hC : 0≤C) (K : ℕ)
    (hMin : 2≤l+r) (hLong : 2*K≤l+r+1) :
    let P := effectivePhysicalLink G x h
    (∀ j,0<j→j≤l+r+1→∀ u v,(P^j) u v≤C/h) →
    (∀ j,K≤j→j≤l+r+1→∀ u v,(P^j) u v≤C/d) →
    |d*(P^(l+r+1)) s s-1|≤e →
    |((offLongRootOrientedFibre N l r G x.val (offLongRootSpokeName s)).card:ℝ)/h^(l+r)-h/d|≤
      h/d*(e+((l+r+1:ℕ):ℝ)^2*C^2/h) := by
  intro P hEntry hMixed hRel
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
    · simp only [if_pos hm]
    · simp only [if_neg hm]
  exact off_long_root_native_clean_count_from_link A P h d C e hh hd hC hModel (l+r) K s hLong
    (off_long_root_link_pow_nonneg P hNon) hEntry hMixed hRel

/-- Apply the common sharp finite link window at equal endpoints.
No additional cap or return assumption remains beyond this actual
window's bounds. The seam consumes one of its J+1 link steps. -/
theorem off_long_root_clean_count_from_actual_nominal_window
    (N : ℕ) (hN : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hG : z.graph.Sublist (physicalCompleteGraph N))
    (x : GraphVertex z.graph) (s : effectivePhysicalSpoke z.graph x)
    (q J l r : ℕ) (hMin : 2≤l+r) (hLong : 2*(q+1)≤l+r+1) (hClip : l+r≤J)
    (ξ : ℝ) :
    let h := sharedBFLD N z.index
    let p := sharedBFLp N z.index
    let d := (N:ℝ)*p
    let P := effectivePhysicalLink z.graph x h
    (∀ j>0,j≤J+1→∀ u v,(P^j) u v≤2/h) →
    (∀ j≥q+1,j≤J+1→∀ u v,(P^j) u v≤2/d) →
    (∀ j≥q+1,j≤J+1→∀ u v,|(P^j) u v-1/d|≤ξ/d) →
    |((offLongRootOrientedFibre N l r z.graph x.val (offLongRootSpokeName s)).card:ℝ)/h^(l+r)-p|≤
      p*(ξ+4*((l+r+1:ℕ):ℝ)^2/h) := by
  intro h p d P hEntry hMixed hReturn
  have hp : 0<p := longInjective_density_pos hN hi
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hd : 0<d := mul_pos hN0 hp
  have hh : 0<h := by unfold h sharedBFLD; exact mul_pos hN0 (pow_pos hp _)
  have hNorm : h/d=p := by
    change (N:ℝ)*p^2/((N:ℝ)*p)=p
    field_simp [hN0.ne',hp.ne']
    ring
  have hRel : |d*(P^(l+r+1)) s s-1|≤ξ := by
    have ht := mul_le_mul_of_nonneg_left (hReturn (l+r+1) (by omega) (by omega) s s) hd.le
    have hCancel : d*(ξ/d)=ξ := by field_simp [hd.ne']
    rw [hCancel] at ht
    have hScale : d*(P^(l+r+1)) s s-1=d*((P^(l+r+1)) s s-1/d) := by
      field_simp [hd.ne']
      ring
    rwa [hScale,abs_mul,abs_of_pos hd]
  have H := off_long_root_physical_nominal_clean_count N l r z.graph hG x s h d 2 ξ hh hd (by norm_num)
    (q+1) hMin hLong (fun j hj hj' u v=>hEntry j hj (by omega) u v)
    (fun j hj hj' u v=>hMixed j hj (by omega) u v) hRel
  rw [hNorm] at H
  convert H using 2
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
