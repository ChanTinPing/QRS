module

public import TrueFourCycleNativeEffectivePortLife
public import TrueFourCycleNativeInitialSignedGuard
@[expose] public section

/-! Effective port lifetime is a measurable function of exactly its
own raw occurrence subarray. This permits the independent product
pushforward without any global shape conditioning. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
noncomputable section

variable {g : Graph} {os : List Offer} {B : ℕ}

def effectivePortLifeOnBlock (ban : Finset Offer) (e : HostEdge g) (d : ℕ)
    (f : Address Unit g (trimOffers os ban) B→ℝ) : ℝ := by
  classical
  let times := ((catalog (outsideSingleCall ban B e)).toFinset.filter
    (fun a=>(timed f catalog nextCall d (nextCall a) (f a)).2=true)).image f
  exact (insert 2 times).min' (Finset.insert_nonempty _ _)

theorem effective_port_life_is_its_block (ban : Finset Offer)
    (get : EffectiveScopedBase g os B ban→ℝ) (e : HostEdge g) (d : ℕ) :
    effectivePortLife ban get e d=effectivePortLifeOnBlock ban e d (fun a=>get (.inr (e,a))) := rfl

set_option maxHeartbeats 8700000 in
theorem measurable_effective_port_life_on_block
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ) :
    Measurable (effectivePortLifeOnBlock (os:=os) (B:=B) ban e d) := by
  classical
  let O := Address Unit g (trimOffers os ban) B
  let root := outsideSingleCall (os:=os) ban B e
  let pool : Finset O := (catalog root).toFinset
  let live (a : O) : Set (O→ℝ) :=
    {f | (timed f catalog nextCall d (nextCall a) (f a)).2=true}
  let times (f : O→ℝ) : Finset ℝ := (pool.filter (fun a=>f∈live a)).image f
  have hMeas (a : O) : MeasurableSet (live a) := by
    have h := scanner_measurable (fun x : O→ℝ=>x) (fun o=>measurable_pi_apply o)
      (catalog∘nextCall) d (fun x=>x a) (measurable_pi_apply a) (catalog (nextCall a))
    have hs := h.event (fun z=>z.2=true)
    convert hs using 1
    ext f
    change (timed f catalog nextCall d (nextCall a) (f a)).2=true ↔
      ((JSP960.BookSingleSurvival.Eager.scanner (catalog∘nextCall) d (f a)
        (catalog (nextCall a))).run f).2=true
    rw [congrArg Prod.snd (timed_reads f catalog nextCall d (nextCall a) (f a))]
  apply measurable_of_Iic
  intro t
  by_cases ht : 2≤t
  · have hFull : effectivePortLifeOnBlock (os:=os) (B:=B) ban e d ⁻¹' Iic t=univ := by
      apply Set.eq_univ_of_forall
      intro f
      apply (Finset.min'_le (insert 2 (times f)) 2 (Finset.mem_insert_self _ _)).trans ht
    rw [hFull]
    exact MeasurableSet.univ
  · have hEq : effectivePortLifeOnBlock (os:=os) (B:=B) ban e d ⁻¹' Iic t =
        ⋃ (a : ↥pool),live a.val ∩ {f : O→ℝ | f a.val≤t} := by
      ext f
      simp only [Set.mem_preimage,Set.mem_Iic,mem_iUnion,mem_inter_iff,mem_setOf_eq,Subtype.exists]
      change (insert 2 (times f)).min' (Finset.insert_nonempty _ _)≤t ↔ _
      constructor
      · intro h
        have hm := Finset.min'_mem (insert 2 (times f)) (Finset.insert_nonempty _ _)
        rcases Finset.mem_insert.mp hm with hz|hz
        · exact (ht (hz ▸ h)).elim
        · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
          obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
          have hle : f a≤t := he.trans_le h
          exact ⟨a,ha,hl,hle⟩
      · rintro ⟨a,ha,hl,ht⟩
        have hz : f a∈times f := Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hl⟩,rfl⟩
        exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem hz)).trans ht
    rw [hEq]
    exact MeasurableSet.iUnion (fun a=>(hMeas a.val).inter (measurableSet_le (measurable_pi_apply a.val) measurable_const))

end
end JSP960.TrueFourCycle
