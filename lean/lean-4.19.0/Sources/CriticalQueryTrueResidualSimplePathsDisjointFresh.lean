module

public import CriticalQueryTrueResidualSimplePathsDisjointTriples
public import TerminalDegreeForkFreshRoster
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits DefectPaths
open scoped List Classical
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

theorem ancestry_address_root (c : Call Root g os L) (p : List (OfferType os))
    (a : Address Root g os L) (ha : a∈ancestryAddresses c p) : a.1.root=c.root := by
  induction p generalizing c with
  | nil => simp [ancestryAddresses] at ha
  | cons q p ih =>
    rcases List.mem_cons.mp ha with he|he
    · exact congrArg (fun a : Address Root g os L=>a.1.root) he
    · exact (ih (nextCall (c,q)) he).trans rfl

variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem TrialSpine.addresses_nodup (P : TrialSpine plan fuel get)
    (hn : (trialsTrace plan fuel get).Nodup) : P.addresses.Nodup := by
  have hp := hn.sublist P.ordered
  rw [ancestry_append_entry] at hp
  exact List.Nodup.of_map Event.enter hp

theorem distinct_root_spine_fresh (P Q : TrialSpine plan fuel get)
    (hn : (trialsTrace plan fuel get).Nodup) (hRoots : P.start.root≠Q.start.root)
    (born : Address Root g os L→ℕ) (U : Finset ℕ)
    (hI : Set.InjOn born (↑(addresses P Q).toFinset : Set (Address Root g os L)))
    (hU : ∀ o∈addresses P Q,born o∉U) :
    degreeFreshAlong U ((addresses P Q).map born) := by
  apply degree_fresh_from_nodup U _
  · have hA := P.addresses_nodup hn
    have hB := Q.addresses_nodup hn
    have hd : P.addresses.Disjoint Q.addresses := by
      intro x hx hy
      exact hRoots ((ancestry_address_root _ _ _ hx).symm.trans (ancestry_address_root _ _ _ hy))
    have hN : (addresses P Q).Nodup := hA.append hB hd
    apply hN.map_on
    intro a ha b hb he
    exact hI (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) he
  · intro v hv
    obtain ⟨o,ho,rfl⟩:=List.mem_map.mp hv
    exact hU o ho

end
end JSP960.TerminalDegreeAdaptive.ManySpines

