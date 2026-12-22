module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryLift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

def offNativeTwoChordPaidPrefixRoster {N s : ℕ} (P : ℕ→Option (ℕ×Bool)) (x y : Edge) (G : Graph) :
    Finset (DegreeGatePlanLabels N s) :=
  (degreeGatePaidPrefixRoster P x G).filter fun f =>
    canonicalEdge (degreeAuxFill f y.1) (degreeAuxFill f y.2)∈G

/-- Both old chords are retained in the same literal motif of the
same accepted host, not multiplied as independently observed
events. The second distinct chord adds exactly one factor p. -/
theorem off_native_actual_two_chord_prefix_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ h≤lowerCommonSteps N,∀ s : ℕ,
      ∀ (P : ℕ→Option (ℕ×Bool)) (x y : Edge),
      x.1<x.2 → y.1<y.2 → x.2<s+2 → y.2<s+2 → x≠y →
      x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      y∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      (3+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((offNativeTwoChordPaidPrefixRoster (N:=N) (s:=s) P x y G).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
          (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_template_mean hc hca hcw hcm K] with N hM
  intro h hh s P x y hx hy hxN hyN hNe hX hY hSize p
  let H := degreeGateSymbolicParents P s
  let E := insert y (insert x (degreeGateSlotTemplate H))
  let A : Finset (Fin (s+2)→Fin N) := univ.filter Function.Injective
  have hP : ∀ i,(H i).1≠(H i).2 := fun i=>(degree_gate_symbolic_parents P s i).1
  have hO : ∀ i,(H i).1< i.val+2 ∧ (H i).2< i.val+2 :=
    fun i=>(degree_gate_symbolic_parents P s i).2
  have hyNot : y∉insert x (degreeGateSlotTemplate H) := by
    simp [hNe.symm,hY,H]
  have hCard : E.card=3+2*s := by
    rw [show E=insert y (insert x (degreeGateSlotTemplate H)) by rfl,
      card_insert_of_notMem hyNot,degree_gate_slot_template_with_chord H hP x hX]
    omega
  have hOrd (e) (he : e∈E) : e.1<e.2 ∧ e.2<s+1+1 := by
    rcases mem_insert.mp he with rfl|he
    · exact ⟨hy,by omega⟩
    rcases mem_insert.mp he with rfl|he
    · exact ⟨hx,by omega⟩
    exact degree_gate_slot_template_legal H hO e he
  have hS : (E.card:ℝ)≤K*(Real.log (N:ℝ))^2 := by rw [hCard]; exact_mod_cast hSize
  have hSub (G : Graph) :
      ((offNativeTwoChordPaidPrefixRoster (N:=N) (s:=s) P x y G).card:ℝ) ≤
        degreeAuxTemplateCount A (degreeAuxPhysicalMotif (N:=N) (v:=s+1) E) G := by
    let R := offNativeTwoChordPaidPrefixRoster (N:=N) (s:=s) P x y G
    let F := degreeAuxPhysicalMotif (N:=N) (v:=s+1) E
    have hr (f : DegreeGatePlanLabels N s) (hf : f∈R) := mem_filter.mp hf
    have hRA : R⊆A := by
      intro f hf
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hr f hf).1).2.1⟩
    have hPay (f : DegreeGatePlanLabels N s) (hf : f∈R) :
        degreeAuxSeedPay (F f) G=1 := by
      obtain ⟨_,_,hRoot,hChord,hLive⟩ := mem_filter.mp (hr f hf).1
      apply ite_eq_left
      intro e he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      rcases mem_insert.mp hb with rfl|hb
      · exact List.mem_toFinset.mpr (hr f hf).2
      · exact degree_gate_symbolic_paid_embed P f x G hRoot hChord hLive (mem_image_of_mem _ hb)
    change (R.card:ℝ)≤∑ f∈A,degreeAuxSeedPay (F f) G
    rw [←show (∑ _f∈R,(1:ℝ))=(R.card:ℝ) by simp]
    calc
      _ = ∑ f∈R,degreeAuxSeedPay (F f) G := sum_congr rfl fun f hf=>(hPay f hf).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hRA (fun _ _ _=>by
        unfold degreeAuxSeedPay
        split_ifs <;> norm_num)
  refine (guardedHostMean_mono _ _ _ _ hSub _ _ _).trans ((hM h hh (s+1) E hOrd hS).trans_eq ?_)
  rw [hCard,Real.rpow_natCast,show s+1+1=2+s by omega]
  rw [pow_add (N:ℝ) 2 s,pow_add p 3 (2*s),pow_mul p 2 s,mul_pow]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
