module

public import TrueFourCycleActualSixOverflowAnnealed
public import TrueFourCycleForwardGoodPairs
@[expose] public section

/-! The stopped four-query overflow for two root edges not jointly
contained in any prefix candidate. This uses the already-proved
capped mixed theorem, with a two-edge seed, not a six-query trace
proxy for the forward word. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def fourTerminalReplica (pivot : Offer) (j : Fin 4) (T : Offer) : Fin 2 :=
  if (j.val=1 ∨ j.val=3) ∧ T=pivot then 1 else 0

def actualFourTerminalJobs {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (pivot : Offer) (x : OfferType os×Fin 2→ℝ) (a b : Call Root g os B) (t : ℝ) :
    List (MixedJob (Address Root g os B) (Call Root g os B) ℝ) :=
  List.ofFn (fun j : Fin 4 =>
    { root := if j.val<2 then a else b,
      cutoff := t,
      get := fun o => rawReplicaPriority os x (fourTerminalReplica pivot j) o.2.val })

theorem actual_four_terminal_inputs {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (pivot : Offer) (x : OfferType os×Fin 2→ℝ) (a b : Call Root g os B) (t : ℝ)
    (hX : Function.Injective x) (offers : Finset Offer) (k : ℕ)
    (hCap : ∀ pick : Offer→Fin 2,¬rawOfferWalkWithin offers (rawReplicaPriority os x pick) k) :
    let Js := actualFourTerminalJobs pivot x a b t
    let len : Js.length=4 := List.length_ofFn
    (∀ J∈Js,J.root=a ∨ J.root=b) ∧
    (∀ J∈Js,J.get=fun o => canonicalJobPriority J o.2.val) ∧
    (∀ J∈Js,Function.Injective (fun T : OfferType os => canonicalJobPriority J T.val)) ∧
    (∀ J∈Js,¬rawOfferWalkWithin offers (canonicalJobPriority J) k) ∧
    (∀ j : Fin Js.length,canonicalJobPriority (Js.get j)=
      rawReplicaPriority os x (fourTerminalReplica pivot (Fin.cast len j))) := by
  intro Js len
  have hGets (j : Fin Js.length) : (Js.get j).get=
      fun o => rawReplicaPriority os x (fourTerminalReplica pivot (Fin.cast len j)) o.2.val := by
    erw [List.get_ofFn]
  have hR (j : Fin Js.length) := canonicalJobPriority_of_raw _ x _ (hGets j)
  have hM (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hJ : J∈Js) :
      ∃ j : Fin Js.length,Js.get j=J := by
    obtain ⟨v,hv,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨v,hv⟩,he⟩
  refine ⟨?_,?_,?_,?_,hR⟩
  · intro J hJ
    obtain ⟨j,rfl⟩ := hM J hJ
    change ((List.ofFn _).get j).root=a ∨ ((List.ofFn _).get j).root=b
    rw [List.get_ofFn]
    dsimp only
    split <;> simp
  · intro J hJ
    obtain ⟨j,rfl⟩ := hM J hJ
    rw [hR]
    exact hGets j
  · intro J hJ
    obtain ⟨j,rfl⟩ := hM J hJ
    rw [hR]
    exact rawReplicaPriority_injective_on_offers x hX _
  · intro J hJ
    obtain ⟨j,rfl⟩ := hM J hJ
    rw [hR]
    exact hCap _

set_option maxHeartbeats 1800000 in
theorem actual_four_terminal_high_excess_decoded
    {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (pivot : Offer)
    (x : OfferType os×Fin 2→ℝ) (hX : Function.Injective x)
    (a b : Call Root g os B) (t : ℝ) (D : ℕ)
    (seen : Finset ℕ) (e f : Edge) (hGood : f∉forwardBadPartner os.toFinset e)
    (ha : (physicalCall a).focus={e}) (hb : (physicalCall b).focus={f})
    (haP : (physicalCall a).parent=none) (hbP : (physicalCall b).parent=none)
    (haD : D+a.history.back.length≤B+1) (hbD : D+b.history.back.length≤B+1)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : ({e,f} : Finset Edge)⊆within seen g.toFinset)
    (hSeen : seen.card≤4) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hCap : ∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D)
    {d eta : ℝ} (hd : 0<d) (hEta : 0≤eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*(19*40))) :
    let seed : Finset Edge := {e,f}
    let P := actualPresentation Root g os B hinit
    let Js := actualFourTerminalJobs pivot x a b t
    let C := 19*40
    let α := ((2*C*4 : ℕ):ℝ)*((1+eta)^2*timeBudget d)
    40≤(extraSnapshot P seed seen (mixedTrace P D Js)).card →
    ∃ (r : Fin (2*C*(4*D)+1)) (j : Fin 41)
      (code : CappedMixedShape n seed.card r.val j.val (40-j.val) C 4)
      (S : DecodedCappedMixed r.val),
      decodeCappedMixed seed seen code=some S ∧
      S.support.card=seed.card+40+2*(r.val+1) ∧ S.support⊆g.toFinset ∧
      x∈cappedMixedEvent (g:=g) seed seen B D 0 (fourTerminalReplica pivot) code ∧
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (cappedMixedEvent (g:=g) (os:=os) seed seen B D 0 (fourTerminalReplica pivot) code)).toReal ≤
      (1+2*d)^(4*C)*α^r.val/(r.val.factorial:ℝ) := by
  intro seed P Js C α hFull
  have hNe : e≠f := fun h => hGood ((forwardBadPartner_mem _ _ _).mpr (Or.inl h.symm))
  have hSize : seed.card=2 := by simp [seed,hNe]
  obtain ⟨hJs,hPrio,hInj,hCap',hRaw⟩ := actual_four_terminal_inputs pivot x a b t hX os.toFinset D hCap
  let rootSet : Set (Call Root g os B) := {z | z=a ∨ z=b}
  have hSeedRoot (z : Call Root g os B) (hz : z∈rootSet) :
      (physicalCall z).focus⊆seed := by
    rcases hz with rfl|rfl
    · rw [ha]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · rw [hb]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hOn (T : Offer) (hT : T∈os) : enabled seed T=true :=
    independent_forward_pair_seed_enabled os.toFinset hGood _ (List.mem_toFinset.mpr hT)
  have hSparse (U : Finset ℕ) : (within U seed).card≤2*U.card := by
    by_cases hu : U.card=0
    · obtain rfl := Finset.card_eq_zero.mp hu
      simp [within]
    · have h := Finset.card_filter_le seed (fun e : Edge => e.1∈U ∧ e.2∈U)
      rw [hSize] at h
      exact h.trans (by omega)
  have hFound :=
    actual_mixed_capped_decoded_witness hinit D Js ⟨0,by simp [Js,actualFourTerminalJobs]⟩ rootSet
      (fun J hJ => hJs J hJ)
      (fun J hJ => (hJs J hJ).elim (fun h => h.symm ▸ haP) (fun h => h.symm ▸ hbP))
      (fun J hJ => (hJs J hJ).elim (fun h => h.symm ▸ haD) (fun h => h.symm ▸ hbD))
      canonicalJobPriority hPrio hInj seed seen hOn hSeedRoot hCanon hBound hSeed (by omega)
      (fun J hJ E hE => (Finset.mem_filter.mp (hSeed (hSeedRoot J.root (hJs J hJ) hE))).2)
      os.toFinset (fun T hT => List.mem_toFinset.mpr hT) hCap' x
      (fun j => fourTerminalReplica pivot (Fin.cast List.length_ofFn j)) hRaw 2 hSparse
      (by omega) 40 hd hEta hLocal
      ((extraSnapshot_nil_card_le_label_square P seen seed).trans_lt
        ((Nat.pow_le_pow_left hSeen 2).trans_lt (by decide))) hFull
  simpa only [Js,C,α,actualFourTerminalJobs,List.length_ofFn,Fin.cast_eq_self] using hFound

end
end JSP960.TrueFourCycle
