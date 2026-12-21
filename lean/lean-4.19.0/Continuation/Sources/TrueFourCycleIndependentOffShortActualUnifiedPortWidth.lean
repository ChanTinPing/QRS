module

public import TrueFourCycleIndependentOffShortActualStoppedSecondMoment
public import TrueFourCycleIndependentOffShortActualReleaseLocalWidth
public import TrueFourCycleIndependentOffShortActualRootTailIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortReleasePortWidth (N L : ℕ) (h : ℝ) : ℝ :=
  let S := degreeGateNormHorizon h
  ∑ m∈range (2*L+1),∑ a∈(range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L),
    (m.choose a:ℝ)*S^(m+1)*(offShortReleaseLocalWidth a (m-a)*((N:ℝ)*h))

/-- Local absolute field and transport share the same physical
short-arm width as the three price terms. Factorials are discarded
only in this nonnegative envelope, not in the signed main kernel. -/
theorem off_short_release_guarded_port_width
    (N i d L : ℕ) (h : ℝ) (hh : 0<h) (good : ℕ→Graph→Prop)
    (hWidth : ∀ a≤L,∀ b≤L,
      guardedHostMean (physicalCompleteOffers N) good
        (fun G=>h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth a b*((N:ℝ)*h)) :
    let S := degreeGateNormHorizon h
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>S*(∑ m∈range (2*L+1),S^m*(∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|)))
      i 0 (physicalCompleteGraph N)≤offShortReleasePortWidth N L h := by
  intro S
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  let w (a b : ℕ) (G : Graph) :=
    h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ)
  let I (m : ℕ) := (range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L)
  let c (m a : ℕ) := (m.choose a:ℝ)*S^(m+1)
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>∑ m∈range (2*L+1),∑ a∈I m,c m a*w a (m-a) G)
    0 i (physicalCompleteGraph N) (fun G _=>?_)).trans ?_
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [off_short_actual_local_field_L1 N d L m G h hh]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨_,haM,_⟩ := Finset.mem_filter.mp ha
    have hm : a+1+(m-a)=m+1 := by omega
    have hFac : (1:ℝ)≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hDiv : ((m.choose a:ℕ):ℝ)/(m.factorial:ℝ)≤(m.choose a:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hFac (Nat.cast_nonneg (m.choose a))
    have hp : ((offShortCleanLocalPorts N d a (m-a) G).card:ℝ)≤
        ((degreeGateNativeMarkedSector N d (a+1) (m-a+1) 1 G).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hMul := mul_le_mul hDiv hp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hb := mul_le_mul_of_nonneg_left hMul (show 0≤S*(S^m*h⁻¹^(m+1)) by positivity)
    rw [mul_assoc S, mul_assoc (S^m)] at hb
    refine hb.trans_eq ?_
    unfold w c
    rw [hm,pow_succ]
    ring
  · rw [offShortGuardedFiniteSum]
    unfold offShortReleasePortWidth
    apply Finset.sum_le_sum
    intro m _
    rw [offShortGuardedFiniteSum]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨ha,_,hb⟩ := Finset.mem_filter.mp ha
    rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left (hWidth a (by have := Finset.mem_range.mp ha; omega)
      (m-a) hb) (by unfold c; positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
