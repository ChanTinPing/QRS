module

public import TrueFourCycleNativeTerminalLowPairMass
public import BookPrivateCavityUnitSupport
public import BookJointSurvivalRawSupportBound
@[expose] public section

/-! All physical replica selectors share one raw walk cut. A walk on
the doubled catalogue permits even more choices, so its factorial
bound pays for this whole event without a union over all selectors. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeReplicaAdj {os : List Offer} (u v : OfferType os×Bool) : Prop :=
  OfferAdj u.1.val v.1.val

theorem native_replica_adjacency_count (os : List Offer) (row : ℕ)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) (u : OfferType os×Bool) :
    (adjNeighborhood nativeReplicaAdj u).card≤6*row := by
  classical
  have hEq : adjNeighborhood nativeReplicaAdj u =
      (adjNeighborhood (fun a b : OfferType os => OfferAdj a.val b.val) u.1) ×ˢ
        (Finset.univ : Finset Bool) := by
    ext q
    simp [nativeReplicaAdj,adjNeighborhood]
  rw [hEq,Finset.card_product,Finset.card_univ,Fintype.card_bool]
  have h := catalogue_neighbor_card_le os row hRows u.1
  omega

theorem native_all_selector_failure_in_doubled_walk {os : List Offer}
    (r : OfferType os×Bool→ℝ) (k : ℕ) (pick : Offer→Fin 2)
    (h : rawOfferWalkWithin os.toFinset (rawReplicaPriority os (nativeFin2Tape r) pick) k) :
    ∃ ls : List (OfferType os×Bool),
      ls.length=k ∧ ls.IsChain nativeReplicaAdj ∧ ls.Pairwise (fun a b => r b<r a) := by
  obtain ⟨ls,hLen,hMem,hChain,hTime⟩ := h
  let key (q : {T // T∈ls}) : OfferType os×Bool :=
    (⟨q.val,hMem q.val q.property⟩,decide ((pick q.val).val=1))
  let C := ls.attach.map key
  have hC : C.map (fun t => t.1.val) = ls := by simp [C,key,List.map_map,Function.comp_def]
  refine ⟨C,by simpa only [List.length_map] using (congrArg List.length hC).trans hLen,?_,?_⟩
  · rw [←hC,List.isChain_map] at hChain
    exact hChain
  · rw [List.pairwise_map]
    rw [←List.attach_map_subtype_val ls,List.pairwise_map] at hTime
    apply hTime.imp
    intro a b hab
    simpa only [key,rawReplicaPriority,dite_eq_left (hMem _ a.property),
      dite_eq_left (hMem _ b.property),nativeFin2Tape] using hab

theorem native_terminal_clock_gate_failure
    (os : List Offer) (k row : ℕ) (hk : 0<k) (hr : 0<row)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) :
    let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (ν {r | ¬nativeTerminalClockGate k r}).toReal ≤
      (2*(os.toFinset.card:ℝ))*(6*(row:ℝ))^k/(k.factorial:ℝ) := by
  intro ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let A : Set (OfferType os×Bool→ℝ) := {r | ¬Function.Injective r ∨ ¬(∀ q,r q∈Icc (0:ℝ) 1)}
  let F : Set (OfferType os×Bool→ℝ) := {r | ∃ ls : List (OfferType os×Bool),
      ls.length=k ∧ ls.IsChain nativeReplicaAdj ∧ ls.Pairwise (fun a b => r b<r a)}
  have hA : ν A=0 := by
    have hAE : ∀ᵐ r ∂ν,r∉A := by
      filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os×Bool) clockMeasure,
        iid_clock_coordinates_unit (I:=OfferType os×Bool)] with r hI hU
      exact fun h => h.elim (fun hn => hn hI) (fun hn => hn (fun q => Ioc_subset_Icc_self (hU q)))
    have hz := ae_iff.mp hAE
    rwa [show {r | ¬r∉A}=A by ext r; simp] at hz
  have hCover : {r | ¬nativeTerminalClockGate k r}⊆A∪F := by
    intro r hr
    by_cases hi : Function.Injective r
    · by_cases hu : ∀ q,r q∈Icc (0:ℝ) 1
      · right
        have hR : ¬(∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset
          (rawReplicaPriority os (nativeFin2Tape r) pick) k) := fun h => hr ⟨hi,hu,h⟩
        push Not at hR
        obtain ⟨pick,hP⟩ := hR
        exact native_all_selector_failure_in_doubled_walk r k pick hP
      · exact Or.inl (Or.inr hu)
    · exact Or.inl (Or.inl hi)
  have hMass := (measure_mono hCover).trans (measure_union_le (μ:=ν) A F)
  rw [hA,zero_add] at hMass
  have hAd := raw_adjacency_walk_mass clockMeasure (nativeReplicaAdj (os:=os))
    (B:=6*row) (by omega) (native_replica_adjacency_count os row hRows) k hk
  have hFin : (((Fintype.card (OfferType os×Bool)*(6*row)^k : ℕ):ℝ≥0∞)*
      (k.factorial:ℝ≥0∞)⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [Nat.factorial_ne_zero])
  have h := ENNReal.toReal_mono hFin (hMass.trans hAd)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_natCast] at h
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  push_cast at h
  simpa only [div_eq_mul_inv,mul_comm (os.toFinset.card:ℝ) 2] using h

end
end JSP960.TrueFourCycle

