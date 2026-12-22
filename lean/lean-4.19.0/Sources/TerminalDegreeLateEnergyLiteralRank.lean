module

public import TerminalDegreeLateEnergyPhysicalSuffix
public import BookJointSurvivalCanonicalWheelGate
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

theorem late_degree_actual_eq_literal (n : ℕ) (G : Graph) (v : Fin n) :
    lateDegreeActual n G v=degreeReal (removalSimpleGraph n G) v := by
  unfold lateDegreeActual degreeReal neighbors hostHits
  apply congrArg (fun s : Finset (Fin n)=> (s.card:ℝ))
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (v ≠ y ∧ edge v.val y.val ∈ G.toFinset) ↔
    (v ≠ y ∧ canonicalEdge v.val y.val ∈ G)
  simp [BookJointSurvival.edge, canonicalEdge]

private theorem late_degree_real_congr {n : ℕ} {G H : SimpleGraph (Fin n)}
    [dg : DecidableRel G.Adj] [dh : DecidableRel H.Adj] (h : G=H) (v : Fin n) :
    @degreeReal _ _ G dg v=@degreeReal _ _ H dh v := by
  subst H
  have hI : dg=dh := Subsingleton.elim _ _
  rw [hI]

theorem native_actual_energy_late_guarded_rank (n : ℕ) (hn : 0<n)
    (H : ℕ) (good : ℕ→Graph→Prop)
    (Q : Graph→Fin n→ℝ) (B : Graph→ℝ) (t : ℝ) (ht : 0<t)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw (physicalCompleteOffers n) G)
        (fun w=>∑ v,(lateDegreeActual n (suffixTerminal (physicalCompleteOffers n) G w) v-Q G v)^2)≤B G) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))≤
      prob (nativeRankSampleLaw n) (fun r => !actualRankGate T H g good r)+
      2/t*(prefixValue T good (fun G=>terminalVectorEnergy (Q G)) H 0 g+
        prefixValue T good B H 0 g) := by
  intro T g
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let D := lateDegreeActual n
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have h := terminal_late_prefix_guarded_energy T H g good D Q B t ht hLate
  dsimp only at h
  let p := PrefixMixture.mean (prefixLaw T H g) (fun w=>if traceGood good 0 g w then (1:ℝ) else 0)
  have hCount : prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r)) =
      prob (mixedLaw T H g)
        (fun w=>decide (t<terminalVectorEnergy (D (suffixTerminal T (host g w.1) w.2)))) := by
    rw [mixed_terminal_probability_eq_one_rank T H g (completeInitial_nodup n)
      (fun G=>decide (t<terminalVectorEnergy (D G))) e]
    change prob (nativeRankSampleLaw n) _=prob (nativeRankSampleLaw n) _
    apply congrArg (prob (nativeRankSampleLaw n))
    funext r
    rw [terminal_energy_real_host]
    apply congrArg (fun f=>decide (t<terminalVectorEnergy f))
    funext v
    exact (late_degree_real_congr (degree_energy_terminal_host_eq n r) v).trans
      (late_degree_actual_eq_literal n _ v).symm
  have hBad : prob (nativeRankSampleLaw n) (fun r => !actualRankGate T H g good r)=1-p := by
    have hC := actual_gate_probability_complement (actualRankLaw T) (actualRankGate T H g good)
    have hQ := actual_rank_gate_prob_eq_guarded_unit T H g (completeInitial_nodup n) good
    rw [hQ] at hC
    change prefixValue T good (fun _=>1) H 0 g+_ = 1 at hC
    rw [prefixValue_eq_mixed_expectation] at hC
    change prob (actualRankLaw T) (fun r => !actualRankGate T H g good r)=1-p
    change p+prob (actualRankLaw T) (fun r => !actualRankGate T H g good r)=1 at hC
    linarith only [hC]
  rw [hCount,hBad]
  exact h

#print axioms native_actual_energy_late_guarded_rank
end
end JSP960.TerminalDegreeAdaptive
