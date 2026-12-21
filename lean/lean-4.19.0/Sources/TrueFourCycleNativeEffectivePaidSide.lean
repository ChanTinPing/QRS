module

public import TrueFourCycleNativeEffectivePaidMarkers
public import TrueFourCycleNativeRetainedReplica
@[expose] public section

/-! A full-fuel paid step entering an ordinary lane is a sweep of
that lane's genuine trimmed private array. Consequently it forces
every unmarked side row before its *actual* incoming clock; no
time or graph monotonicity of the removal process is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def effectivePrivateArray (ban : Finset Offer) (e : HostEdge g)
    (f : EffectiveScopedBase g os B ban→ℝ)
    (a : Address Unit g (trimOffers os ban) B) : ℝ := f (.inr (e,a))

set_option maxHeartbeats 1700000 in
theorem effective_private_after_ordinary_paid_step
    (seed : Finset Edge) (ban : Finset Offer)
    (o : Address Root g os B) (off : o.2.val∉ban)
    (e : HostEdge g) (he : logicalSeedPort seed ban o=some e)
    (f : EffectiveScopedBase g os B ban→ℝ)
    (k : ℕ) (hCap : k+1+o.1.history.back.length≤B) :
    let get := f∘logicalMarkerOf (Root:=Root) seed ban
    let priv := effectivePrivateArray ban e f
    let c := logicalPrivateReroot ban e (nextCall o)
    get o=priv (logicalPrivateAddress ban e o off) ∧
      (timed get (logicalEffectiveCatalog ban) nextCall k (nextCall o) (get o)).2 =
      (timed priv catalog nextCall k c (get o)).2 := by
  intro get priv c
  let tape : ScopeKeys g os B ban Unit→ℝ := fun q=>f q.1
  have hLen : o.1.history.back.length<B := by omega
  have hPush : (nextCall o).history.back=o.2::o.1.history.back := History.push_back_of_lt _ _ hLen
  have hHead : (nextCall o).history.back.head?=(nextCall o).parent := by
    rw [hPush,List.head?_cons]; rfl
  have hRoom : k+(nextCall o).history.back.length≤B := by rw [hPush,List.length_cons]; omega
  have hOut := ordinaryPrivateTail_offcore_next_nonempty ban o off (by omega)
  have hPort (T : OfferType os) : logicalSeedPort seed ban (nextCall o,T)=some e :=
    (logicalSeedPort_along_private_child seed ban o off hLen T).trans he
  refine ⟨?_,?_⟩
  · exact congrArg tape (scoped_private_clock_when_port_known seed ban e o off he ())
  · exact logical_effective_outside_is_private_occurrence_scanner seed ban e tape (fun _=>())
      k (nextCall o) (get o) hRoom hHead hOut hPort

theorem effective_private_paid_side_row
    (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B)
    (off : o.2.val∉ban) (e : HostEdge g) (he : logicalSeedPort seed ban o=some e)
    (f : EffectiveScopedBase g os B ban→ℝ) (k : ℕ)
    (hCap : k+2+o.1.history.back.length≤B)
    (retained : Set (List (OfferType (trimOffers os ban))))
    (t : ℝ) (hTime : t≤f (logicalMarkerOf seed ban o))
    (hPay : (timed (f∘logicalMarkerOf (Root:=Root) seed ban)
      (logicalEffectiveCatalog ban) nextCall (k+1) (nextCall o) (f (logicalMarkerOf seed ban o))).2=true) :
    privateRowPass (retainedSideCatalog retained (logicalPrivateReroot ban e (nextCall o))) k t
      (effectivePrivateArray ban e f) := by
  let c := logicalPrivateReroot ban e (nextCall o)
  let priv := effectivePrivateArray ban e f
  have h := (effective_private_after_ordinary_paid_step seed ban o off e he f (k+1) (by omega)).2
  have hAt : (timed priv catalog nextCall (k+1) c (f (logicalMarkerOf seed ban o))).2=true :=
    h.symm.trans hPay
  apply (private_row_pass_iff (retainedSideCatalog retained c) k t priv).mpr
  intro a ha ht
  have hRej := (timed_succ_bit_iff_all_earlier_reject priv catalog nextCall k c _).mp hAt a
    (retainedSideCatalog_subset retained c ha) (ht.trans_le hTime)
  unfold rawFailed
  exact (congrArg Prod.snd (timed_reads priv catalog nextCall k (nextCall a) (priv a))).symm.trans hRej

end
end JSP960.TrueFourCycle

