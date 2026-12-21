module

public import TrueFourCycleThinFullZeroSectorPath
public import TrueFourCycleThinOldSectorPath
public import TrueFourCycleThinNestedSectorPath
public import TrueFourCycleThinDirtySectorPayment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def OffThinFreshReturnSchedule (r : ℕ) (base : Offer) : Prop :=
  ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,
    ∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinRetainedSectorPathSmall r L base depth .returnShort ∧
      OffThinRetainedSectorPathSmall r L base depth .returnLong

private theorem off_thin_native_owner_schedule (r : ℕ) (base : Offer)
    (hFresh : OffThinFreshReturnSchedule r base) :
    ∃ L : ℕ,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ s : OffSecondSector,s≠.injectiveDisjoint→OffThinRetainedSectorPathSmall r L base depth s := by
  obtain ⟨Li,hI⟩ := off_thin_actual_injective_long_path r base
  obtain ⟨Lo,hO⟩ := off_thin_actual_old_sector_path r base
  obtain ⟨Lf,hF⟩ := hFresh
  let L := max Li (max Lo Lf)
  obtain ⟨A,hA⟩ := off_thin_actual_injective_short_path r L base
  obtain ⟨B,hB⟩ := hI L (le_max_left _ _)
  obtain ⟨C,hC⟩ := hO L ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨E,hE⟩ := hF L ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨F,hF⟩ := off_thin_actual_nested_path r L base
  obtain ⟨H,hH⟩ := off_thin_retained_dirty_path_tails r L L base
  let D (N i : ℕ) := max (max (A N i) (B N i)) (max (max (C N i) (E N i)) (max (F N i) (H N i)))
  refine ⟨L,D,?_⟩
  intro depth hd s hs
  have hAt (N i : ℕ) := hd N i
  simp only [D,max_le_iff] at hAt
  have h₁ : ∀ N i,A N i≤depth N i := fun N i=>(hAt N i).1.1
  have h₂ : ∀ N i,B N i≤depth N i := fun N i=>(hAt N i).1.2
  have h₃ : ∀ N i,C N i≤depth N i := fun N i=>(hAt N i).2.1.1
  have h₄ : ∀ N i,E N i≤depth N i := fun N i=>(hAt N i).2.1.2
  have h₅ : ∀ N i,F N i≤depth N i := fun N i=>(hAt N i).2.2.1
  have h₆ : ∀ N i,H N i≤depth N i := fun N i=>(hAt N i).2.2.2
  cases s with
  | nested => exact hF depth h₅
  | injectiveDisjoint => exact (hs rfl).elim
  | injectiveShort => exact hA depth h₁
  | injectiveLong => exact hB depth h₂
  | returnOld => exact hC depth h₃
  | returnShort => exact (hE depth h₄).1
  | returnLong => exact (hE depth h₄).2
  | sharedDirty => exact hH depth h₆ .sharedDirty (by decide)
  | disjointDirty => exact hH depth h₆ .disjointDirty (by decide)
  | disjointOne => exact hH depth h₆ .disjointOne (by decide)
  | disjointTwo => exact hH depth h₆ .disjointTwo (by decide)

theorem off_thin_actual_path_of_fresh_returns (base : Offer)
    (hFresh : ∀ r,OffThinFreshReturnSchedule r base) :
    NativeThinSignedPathSmall base := by
  have H (r : ℕ) := off_thin_native_owner_schedule r base (hFresh r)
  exact off_thin_actual_path_of_native_sector_tails base (fun r=>(H r).choose)
    (fun r=>(H r).choose_spec.choose) (fun r=>(H r).choose_spec.choose_spec)

#print axioms off_thin_actual_path_of_fresh_returns
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
