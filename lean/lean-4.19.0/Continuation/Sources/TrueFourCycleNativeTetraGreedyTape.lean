module

public import TrueFourCycleNativeEffectiveNamedGates
public import TrueFourCycleNativeEffectivePortDepthTail
public import TrueFourCycleNativeConePackBitAgreement
public import TrueFourCycleEffectiveUsedPortTape
@[expose] public section

/-! The actual marked tetrahedron packs into three named marks and
six distinct physical private banks. On raw-stable tapes the six
port lifetimes and the earliest available face determine all three
routed reads. No use is made of the probability of ownership. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev TetraPortKey := Fin 3⊕Fin 3

def tetraGreedyResources (i : Fin 3) : Finset TetraPortKey :=
  insert (.inl i) ((Finset.univ.erase i).map Function.Embedding.inr)

theorem tetra_greedy_faces_intersect :
    ∀ i j,i≠j→¬Disjoint (tetraGreedyResources i) (tetraGreedyResources j) := by decide

theorem tetra_greedy_seed_belongs_iff (i j : Fin 3) :
    Sum.inl j∈tetraGreedyResources i↔j=i := by simp [tetraGreedyResources]

def packedTetraRead (mark : Fin 3→ℝ) (life : TetraPortKey→ℝ) (i : Fin 3) (t : ℝ) : ℝ := by
  classical
  exact pathBoolWeight (decide (t<life (.inl i) ∧
    ¬(winsGate tetraGreedyResources mark life i ∧ mark i<t)))

structure NativeDisabledTetraRoles (g : Graph) (os : List Offer) (ban : Finset Offer) where
  faces : Fin 3↪OfferType os
  ports : TetraPortKey↪HostEdge g
  exhaust : ∀ U∈os,U∈ban↔∃ i,(faces i).val=U
  incidence : ∀ i,namedGateResources g (faces i).val=(tetraGreedyResources i).map ports

def nativeTetraGreedyPack (R : NativeDisabledTetraRoles g os ban) (d : ℕ)
    (x : EffectiveScopedBase g os B ban→ℝ) : (Fin 3→ℝ)×(TetraPortKey→ℝ) :=
  (fun i=>x (.inl (R.faces i)),fun e=>effectivePortLife ban x (R.ports e) d)

theorem native_tetra_greedy_pack_preserves (R : NativeDisabledTetraRoles g os ban) (d : ℕ) :
    MeasurePreserving (nativeTetraGreedyPack (B:=B) R d) (PriorityClockLaw.clockMeasure clockMeasure)
      ((Measure.pi fun _ : Fin 3=>clockMeasure).prod
        (Measure.pi fun i : TetraPortKey=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d (R.ports i))) := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have h := effective_used_named_and_port_lifetimes_preserve
    (fun _ : EffectiveScopedBase g os B ban=>clockMeasure) R.faces R.ports
    (fun e=>effectivePortLifeOnBlock (os:=os) (B:=B) ban e d)
    (fun e=>measurable_effective_port_life_on_block ban e d)
  unfold nativeTetraGreedyPack nativeEffectivePortLifeLaw
  simp only [effective_port_life_is_its_block,PriorityClockLaw.clockMeasure]
  exact h

theorem tetra_past_gate_count_le_three (m : Fin 3→ℝ) (t : ℝ) : pastGateCount m t≤3 := by
  unfold pastGateCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 3)

set_option maxHeartbeats 18000000 in
theorem native_tetra_bits_equal_packed_off_raw_depth_failure
    (R : NativeDisabledTetraRoles g os ban) (hinit : ∀ U∈os,Eligible g U)
    (d q : ℕ) (hq : d+4≤q) (tag : Fin 3→Root) (t : Fin 3→ℝ) (ht : ∀ i,t i≤1) :
    let H := EffectiveScopedBase g os B ban
    let r (i : Fin 3) := rootCall (os:=os) (L:=B) (tag i) {R.ports (.inl i)}
    ∀ᵐ x : H→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),
      (∀ e : TetraPortKey,
        ¬RawReach (effectivePortClock ban x (R.ports e)) catalog nextCall (d+1)
          (outsideSingleCall ban B (R.ports e)) 2) →
      let z := nativeTetraGreedyPack (B:=B) R d x
      ∀ i,nativeEffectivePathRead ban q (r i) (t i) x=packedTetraRead z.1 z.2 i (t i) := by
  classical
  intro H r
  let P : Measure (H→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hTie : ∀ᵐ x ∂P,∀ (j : H) (i : Fin 3),x j≠t i :=
    Filter.eventually_all.mpr (fun j=>Filter.eventually_all.mpr (fun i=>
      Measure.ae_eval_ne (fun _ : H=>clockMeasure) j (t i)))
  filter_upwards [PriorityClockLaw.ae_injective (I:=H) clockMeasure,
    iid_clock_coordinates_unit (I:=H),hTie] with x hInj hUnit hFixed hRaw
  let mark (j : Fin 3) := x (.inl (R.faces j))
  let life (e : HostEdge g) := effectivePortLife ban x e d
  let used : Finset (HostEdge g) := Finset.univ.map R.ports
  let S := {s : ℝ | (∃ j,s=t j)∨∃ j,s=mark j}
  have hS (s : ℝ) (hs : s∈S) : s<2 := by
    rcases hs with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (ht j).trans_lt (by norm_num)
    · exact (hUnit (.inl (R.faces j))).2.trans_lt (by norm_num)
  have hPort (k : ℕ) (hk : d+1≤k) (e : HostEdge g) (he : e∈used) (s : ℝ) (hs : s∈S) :
      routedOutsideBit ban x k e s=true↔s<life e := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp he
    refine effective_port_life_stable_on_real_private_raw_cut ban x _ d k hk (hRaw p) s (hS s hs) ?_
    intro a _
    rcases hs with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact hFixed _ j
    · intro h
      cases hInj h
  let A (i : Fin 3) := namedGateResources g (R.faces i).val
  have hUsed (i : Fin 3) : A i⊆used := by
    intro e he
    rw [show A i=(tetraGreedyResources i).map R.ports from R.incidence i] at he
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hm : Function.Injective mark := fun _ _ h=>R.faces.injective (Sum.inl.inj (hInj h))
  have hInter (i j : Fin 3) (hij : i≠j) : ¬Disjoint (A i) (A j) := by
    intro h
    obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp (tetra_greedy_faces_intersect i j hij)
    apply (Finset.disjoint_left.mp h)
    · change R.ports e∈namedGateResources g (R.faces i).val
      rw [R.incidence i]
      exact Finset.mem_map.mpr ⟨e,he,rfl⟩
    · change R.ports e∈namedGateResources g (R.faces j).val
      rw [R.incidence j]
      exact Finset.mem_map.mpr ⟨e,hf,rfl⟩
  let b := q-d
  have hqb : d+b=q := by dsimp [b]; omega
  dsimp only
  intro i
  have hCount : pastGateCount mark (t i)<b := (tetra_past_gate_count_le_three mark _).trans_lt (by dsimp [b]; omega)
  have hStable := actual_routed_named_gates_agree_with_port_recurrence hinit ban x R.faces R.exhaust
    used hUsed life S (fun j=>Or.inr ⟨j,rfl⟩) d hPort b (r i) (t i) (Or.inl ⟨i,rfl⟩)
      (by change ({R.ports (.inl i)}:Finset (HostEdge g)).card≤1; simp)
      (by intro e he; have hE : e=R.ports (.inl i) := Finset.mem_singleton.mp he
          subst e; exact Finset.mem_map.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩)
      (fun _ h=>by cases h) hCount
  rw [hqb] at hStable
  have hBit := pairwise_intersecting_gate_routed_read A mark life hm hInter
    (effectiveGateRead A mark life) (fun _ _ _=>Iff.rfl) b (r i).focus (t i) hCount
  have hWin (j : Fin 3) : winsGate A mark life j↔
      winsGate tetraGreedyResources mark (fun e=>life (R.ports e)) j := by
    have hLive (k : Fin 3) : liveGate A mark life k↔
        liveGate tetraGreedyResources mark (fun e=>life (R.ports e)) k := by
      unfold liveGate
      rw [show A k=(tetraGreedyResources k).map R.ports from R.incidence k]
      simp only [Finset.forall_mem_map]
    simp only [winsGate,hLive]
  have hTouch (j : Fin 3) : Disjoint (A j) (r i).focus↔j≠i := by
    rw [show (r i).focus={R.ports (.inl i)} from rfl,Finset.disjoint_singleton_right]
    rw [show A j=(tetraGreedyResources j).map R.ports from R.incidence j]
    simp [tetra_greedy_seed_belongs_iff,eq_comm]
  have hOn := hStable.trans hBit
  have hDone : ((timed (x∘realRoutedEffectiveKey (Root:=Root) ban)
      (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) q (.inl (r i)) (t i)).2=true)↔
      (t i<life (R.ports (.inl i)) ∧
        ¬(winsGate tetraGreedyResources mark (fun e=>life (R.ports e)) i ∧ mark i<t i)) := by
    rw [hOn]
    refine and_congr (by change (∀ e∈({R.ports (.inl i)}:Finset (HostEdge g)),t i<life e)↔_; simp) ?_
    simp_rw [hTouch,hWin]
    constructor
    · intro h e
      exact h i e.1 e.2 rfl
    · intro h j hw ht he
      subst j
      exact h ⟨hw,ht⟩
  unfold nativeEffectivePathRead packedTetraRead
  apply congrArg pathBoolWeight
  refine Bool.eq_iff_iff.mpr (hDone.trans ?_)
  exact ⟨fun h=>decide_eq_true h,fun h=>of_decide_eq_true h⟩

end
end JSP960.TrueFourCycle
