module

public import TrueFourCycleNativeEffectiveCorePortDecompose
public import BookJointSurvivalCommonFuel
@[expose] public section

/-! A routed bank has a single per-port death clock on its actual full
logical address tape. Use sentinel 2 so it is distinguished from all
query horizons ≤1. Stability needs a real private raw cutoff, not a
shared physical type clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}

def effectivePortClock (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ) (e : HostEdge g)
    (a : Address Unit g (trimOffers os ban) B) : ℝ := get (.inr (e,a))

def effectivePortKillerMarks (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (d : ℕ) : Finset ℝ := by
  classical
  let f := effectivePortClock ban get e
  exact ((catalog (outsideSingleCall ban B e)).toFinset.filter
    (fun a=>(timed f catalog nextCall d (nextCall a) (f a)).2=true)).image f

def effectivePortLife (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ) (e : HostEdge g)
    (d : ℕ) : ℝ :=
  (insert 2 (effectivePortKillerMarks ban get e d)).min' (Finset.insert_nonempty _ _)

theorem effective_port_killer_membership (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (d : ℕ) (u : ℝ) :
    let f := effectivePortClock ban get e
    u∈effectivePortKillerMarks ban get e d ↔
      ∃ a∈catalog (outsideSingleCall ban B e),f a=u ∧
        (timed f catalog nextCall d (nextCall a) (f a)).2=true := by
  classical
  intro f
  unfold effectivePortKillerMarks
  simp only [Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  exact ⟨fun ⟨a,⟨ha,hb⟩,hm⟩=>⟨a,ha,hm,hb⟩,fun ⟨a,ha,hm,hb⟩=>⟨a,⟨ha,hb⟩,hm⟩⟩

theorem routed_outside_bit_eq_le_effective_port_life
    (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ) (e : HostEdge g)
    (d : ℕ) (t : ℝ) (ht : t≤2) :
    routedOutsideBit ban get (d+1) e t=true ↔ t≤effectivePortLife ban get e d := by
  classical
  unfold routedOutsideBit effectivePortLife
  rw [timed_succ_bit_iff_all_earlier_reject]
  constructor
  · intro h
    apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact ht
    · obtain ⟨a,ha,hm,hb⟩ := (effective_port_killer_membership ban get e d u).mp hu
      apply le_of_not_gt
      intro hn
      have hCut : effectivePortClock ban get e a<t := by rwa [hm]
      have hA := h a ha hCut
      change (timed (effectivePortClock ban get e) catalog nextCall d (nextCall a)
        (effectivePortClock ban get e a)).2=false at hA
      rw [hb] at hA
      cases hA
  · intro h a ha hA
    change (timed (effectivePortClock ban get e) catalog nextCall d (nextCall a)
      (effectivePortClock ban get e a)).2=false
    cases hb : (timed (effectivePortClock ban get e) catalog nextCall d (nextCall a)
      (effectivePortClock ban get e a)).2 with
    | false => rfl
    | true =>
      have hm := (effective_port_killer_membership ban get e d (effectivePortClock ban get e a)).mpr
        ⟨a,ha,rfl,hb⟩
      exact False.elim ((not_lt_of_ge (h.trans (Finset.min'_le _ _ (Finset.mem_insert_of_mem hm)))) hA)

set_option maxHeartbeats 5800000 in
theorem effective_port_life_stable_on_real_private_raw_cut
    (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ) (e : HostEdge g)
    (d k : ℕ) (hk : d+1≤k)
    (hDepth : ¬RawReach (effectivePortClock ban get e) catalog nextCall (d+1)
      (outsideSingleCall ban B e) 2)
    (t : ℝ) (ht : t<2)
    (hne : ∀ a∈catalog (outsideSingleCall ban B e),effectivePortClock ban get e a≠t) :
    routedOutsideBit ban get k e t=true ↔ t<effectivePortLife ban get e d := by
  have hLoc : ¬RawReach (effectivePortClock ban get e) catalog nextCall (d+1)
      (outsideSingleCall ban B e) t :=
    fun h=>hDepth (rawReach_mono_cut _ _ _ _ _ ht.le h)
  have hBit : routedOutsideBit ban get k e t=routedOutsideBit ban get (d+1) e t := by
    unfold routedOutsideBit
    exact congrArg Prod.snd (timed_agrees_above_raw_bound (effectivePortClock ban get e)
      catalog nextCall (d+1) k (d+1) _ t hk le_rfl hLoc)
  have hDiff : t≠effectivePortLife ban get e d := by
    intro h
    have hm : t∈insert 2 (effectivePortKillerMarks ban get e d) := by
      rw [h]
      exact Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact (lt_irrefl _ ht)
    · obtain ⟨a,ha,haT,_⟩ := (effective_port_killer_membership ban get e d t).mp hm
      exact hne a ha haT
  rw [hBit,routed_outside_bit_eq_le_effective_port_life ban get e d t ht.le]
  exact ⟨fun h=>lt_of_le_of_ne h hDiff,le_of_lt⟩

end
end JSP960.TrueFourCycle
