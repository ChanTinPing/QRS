module

public import TrueFourCycleLongInjectiveActualCommonCount
public import TrueFourCycleIndependentOffShortTrueRootForkRoster
public import TrueFourCycleIndependentOffShortActualFootprintTable
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveOriginalRootMarkBank (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer) :
    Finset DegreeGateHostMarkedObject :=
  ((degreeGatePhysicalRootMarks N d G e τ).map
    (fun z=>((e,(z.1.1.1,z.2.1.1.1),τ):DegreeGateHostMarkedObject))).toFinset

theorem longInjective_original_root_mark_native_sector
    (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e τ) :
    z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  let U := (degreeGatePhysicalTauRoster N d G e τ).toList
  have hs : x∈degreeGateTwoMarks U := hx
  have H := degree_gate_two_marks_roster U (Finset.nodup_toList _) x.1 x.2.1 x.2.2 hs
  let m := x.1.val
  let n := x.2.1.val
  have hτ : m.2=τ := (mem_filter.mp (Finset.mem_toList.mp H.1)).2
  have hτ' : n.2=τ := (mem_filter.mp (Finset.mem_toList.mp H.2.1)).2
  refine mem_biUnion.mpr ⟨e,he,mem_image.mpr
    ⟨(m,n),mem_filter.mpr ⟨mem_product.mpr ⟨x.1.property,x.2.1.property⟩,?_,?_,rfl,rfl,?_⟩,?_⟩⟩
  · exact fun h=>H.2.2.1 (Subtype.ext h)
  · exact hτ.trans hτ'.symm
  · exact (longInjective_common_count_spec m.1 n.1).2.2
  · change (e,(m.1,n.1),m.2)=(e,(m.1,n.1),τ)
    rw [hτ]

/-- This is the single literal paint test used by both charts.
A dependent native lift is constructed only for admitted physical
one-orientation atoms; there is no off-support arbitrary lift. -/
def longInjectiveOriginalFullZeroAt
    (N d : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) : Prop :=
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let K := offNativeSelectedMarkLift N d z.2.1.1.length z.2.1.2.length
    (longInjectiveCommonCount z) G base z hz
  let U := offShortFormalPairSupport C hs K.t K.u K.ht K.hu
  Set.InjOn C.φ (↑U : Set ℕ)

def longInjectiveOriginalFullZeroBank
    (N d : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G)) :
    Finset DegreeGateHostMarkedObject :=
  let A := longInjectiveOriginalRootMarkBank N d G e τ
  let P (z : ↥A) : Prop :=
    offShortTrueNonnested z.val.2.2 z.val.2.1.1 z.val.2.1.2 ∧
    longInjectiveOriginalFullZeroAt N d G base z.val
      (longInjective_original_root_mark_native_sector N d G e τ he z.val z.property)
  (A.attach.filter P).map ⟨Subtype.val,Subtype.val_injective⟩

theorem longInjective_original_fullZero_read
    (N d : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) :
    z∈longInjectiveOriginalFullZeroBank N d G base e τ he ↔
      ∃ h : z∈longInjectiveOriginalRootMarkBank N d G e τ,
        offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧
        longInjectiveOriginalFullZeroAt N d G base z
          (longInjective_original_root_mark_native_sector N d G e τ he z h) := by
  classical
  constructor
  · intro H
    obtain ⟨w,hw,rfl⟩ := mem_map.mp H
    exact ⟨w.property,(mem_filter.mp hw).2⟩
  · rintro ⟨hz,h⟩
    exact mem_map.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩

theorem longInjective_full_zero_card_iff {φ : ℕ→ℕ} {U : Finset ℕ} :
    U.card-(U.image φ).card=0 ↔ Set.InjOn φ (↑U : Set ℕ) := by
  rw [←Finset.card_image_iff]
  have h := Finset.card_image_le (s:=U) (f:=φ)
  omega
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
