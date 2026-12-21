module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpineClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_roster_ancestral (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m o : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (ho : DegreeGateStrictCone o m.1) : o∈degreeGateDirectRoster T d e p := by
  induction d generalizing e p m o with
  | zero => simp [degreeGateDirectRoster] at hm
  | succ d ih =>
    rcases m with ⟨M,v⟩
    rcases o with ⟨W,t⟩
    obtain ⟨r,L,hL⟩ := ho
    change (W++[(t,r)])++L=M at hL
    subst M
    cases W with
    | nil =>
      have hSpec := (degree_gate_direct_roster_spec T (d+1) e p ((t,r)::L) v).mp hm
      obtain ⟨hT,hP,hE,_,_,_⟩ := hSpec.1
      exact (degree_gate_direct_root_offer T d e p t).mpr (mem_filter.mpr ⟨hT,hP,hE⟩)
    | cons a W =>
      obtain ⟨u,y⟩ := a
      change ((u,y)::((W++[(t,r)])++L),v)∈degreeGateDirectRoster T (d+1) e p at hm
      have hSpec := (degree_gate_direct_roster_spec T (d+1) e p _ v).mp hm
      obtain ⟨hT,hP,hE,hY,hne,_⟩ := hSpec.1
      have hU : u∈degreeGateFirstOffers T e p := mem_filter.mpr ⟨hT,hP,hE⟩
      have hR : y∈degreeGateFirstChildren e u := mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hY⟩
      have hmC := (degree_gate_direct_child_roster T d e p u y hU hR (((W++[(t,r)])++L),v)).mp hm
      exact (degree_gate_direct_child_roster T d e p u y hU hR (W,t)).mpr
        (ih y (some u) _ _ hmC ⟨r,L,rfl⟩)

theorem degree_gate_mixed_path_witness_bound (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (μ : Offer→Measure ℝ) [∀ t,IsProbabilityMeasure (μ t)]
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p) (s : ℝ) :
    let G := degreeGateDirectRoster T d e p
    let K := degreeGateEdgeCatalog T
    let P := degreeGateMixedSelected G m n
    let O := degreeGateMixedOff G e m n
    let L (x : ↥P→ℝ) := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
    let A := {x | DegreeGatePositiveSpine (L x) s m.1 ∧ DegreeGatePositiveSpine (L x) s n.1}
    (Measure.pi fun q : ↥G=>μ q.1.2)
       {x | degreeGateSecondBit (fun a b=>degreeGateTruth
         (degreeGateDirectSurvives T d e p
           (degreeGateTwoMarkClock (degreeGateDirectTapeExtend T d e p x) m n a b) s))≠0} ≤
      ∫⁻ y in A, ∏ o : ↥O, (1-
        K.gatedBranchLaw μ (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2
          (K.gatedHit (d-o.1.1.length-1) (degreeGateWordEnd e o.1.1) o.1.2
            (degreeGateIncoming (L y) s o.1.1)))
          ∂(Measure.pi fun z : ↥P=>μ z.1.2) := by
  intro G K P O L A
  have hPG : P⊆G := filter_subset _ _
  have hOG : O⊆G := filter_subset _ _
  let g : ↥P→↥G := fun z=>⟨z.1,hPG z.2⟩
  have hL (u : DegreeGateWordOffer) : Measurable (fun x=>L x u) :=
    degree_gate_restricted_tape_measurable (Subtype.val : ↥P→DegreeGateWordOffer) u
  have hA : MeasurableSet A :=
    (degree_gate_positive_spine_measurable L (fun _=>s) m.1 hL measurable_const).inter
      (degree_gate_positive_spine_measurable L (fun _=>s) n.1 hL measurable_const)
  let time (o : ↥O) (x : ↥P→ℝ) := degreeGateIncoming (L x) s o.1.1
  have hTime (o : ↥O) : Measurable (time o) :=
    degree_gate_incoming_measurable L (fun _=>s) o.1.1 hL measurable_const
  rw [←degree_gate_actual_off_path_witness_mass T d e p μ P O hPG hOG
    (degree_gate_mixed_off_disjoint G e m n) (degree_gate_mixed_off_avoid G e m n) A hA time hTime]
  apply measure_mono
  intro x hX
  change _≠0 at hX
  let C := degreeGateDirectTapeExtend T d e p x
  let D := L (fun a=>x (g a))
  change degreeGateSecondBit (fun a b=>degreeGateTruth
    (degreeGateDirectSurvives T d e p (degreeGateTwoMarkClock C m n a b) s))≠0 at hX
  have hBase (u : DegreeGateWordOffer) (hU : u∈P) : C u=D u := by
    have hF : Function.Injective (Subtype.val : ↥P→DegreeGateWordOffer) := Subtype.val_injective
    change degreeGateDirectTapeExtend T d e p x u =
      degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) (fun a=>x (g a)) u
    rw [show u=((⟨u,hU⟩ : ↥P).1) from rfl,degreeGateRestrictedTapeExtend,hF.extend_apply]
    have hUG : u∈degreeGateDirectRoster T d e p := hPG hU
    simp [degreeGateDirectTapeExtend,g,hUG]
  have hSel (u : DegreeGateWordOffer)
      (hu : DegreeGateStrictCone u m.1 ∨ DegreeGateStrictCone u n.1) : u∈P := by
    rcases hu with hl|hr
    · exact mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p m u hm hl,Or.inl (Or.inr hl)⟩
    · exact mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p n u hn hr,Or.inr (Or.inr hr)⟩
  obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := degree_gate_two_mark_spines T d e p C s m n hm hn hX
  have hM := degree_gate_positive_spine_real T d e C _ s m (fun z=>degree_gate_one_toggle_zero_or C n z b) hb
  have hN := degree_gate_positive_spine_real T d e C _ s n (fun z=>degree_gate_one_toggle_zero_or C m z a) ha
  refine ⟨⟨(degree_gate_positive_spine_congr C D s m.1 (fun u hu=>hBase u (hSel u (Or.inl hu)))).mp hM,
       (degree_gate_positive_spine_congr C D s n.1 (fun u hu=>hBase u (hSel u (Or.inr hu)))).mp hN⟩,?_⟩
  intro o
  obtain ⟨hO,hVisit,hAVm,hAVn⟩ := mem_filter.mp o.2
  have hI : degreeGateIncoming C s o.1.1=degreeGateIncoming D s o.1.1 := by
    apply degree_gate_incoming_clocks_eq
    intro u hu
    apply hBase u
    apply hSel u
    exact hVisit.imp
      (fun hv=>degree_gate_strict_cone_visiting_ancestor e m.1 o.1.1 hv u hu)
      (fun hv=>degree_gate_strict_cone_visiting_ancestor e n.1 o.1.1 hv u hu)
  have hF := degree_gate_mixed_actual_off_witness T d e p C s m n o.1 hm hn hO hX hVisit hAVm hAVn
  rw [hI] at hF
  exact hF

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
