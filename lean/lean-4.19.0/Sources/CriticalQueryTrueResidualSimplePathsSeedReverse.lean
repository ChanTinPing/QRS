module

public import CriticalQueryTrueResidualSimplePathsSeedRoster
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem residual_simple_seed_roster_reverse (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) :
    (residualSimpleThreeSeedRoster G x z).map (Equiv.prodComm V V).toEmbedding=
      residualSimpleThreeSeedRoster G z x := by
  ext q
  rcases q with ⟨v,u⟩
  constructor
  · intro h
    obtain ⟨q,hq,hEq⟩ := mem_map.mp h
    rcases q with ⟨s,t⟩
    change (t,s)=(v,u) at hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl,rfl⟩
    rw [residual_simple_seed_roster_membership] at hq ⊢
    simp only [mem_erase,neighbors,hostHits,mem_filter,mem_univ,true_and] at hq ⊢
    exact ⟨⟨hq.2.1,hq.2.2.1⟩,⟨hq.1.1,hq.1.2,hq.2.2.2.symm⟩⟩
  · intro h
    refine mem_map.mpr ⟨(u,v),?_,rfl⟩
    rw [residual_simple_seed_roster_membership] at h ⊢
    simp only [mem_erase,neighbors,hostHits,mem_filter,mem_univ,true_and] at h ⊢
    exact ⟨⟨h.2.1,h.2.2.1⟩,⟨h.1.1,h.1.2,h.2.2.2.symm⟩⟩

theorem residual_simple_seed_second_pin (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z u : V) (B : ℕ) (hB : ∀ a,a≠z → (hostHits G a (neighbors G z)).card≤B) :
    ((residualSimpleThreeSeedRoster G x z).filter (fun e=>e.2=u)).card≤B := by
  let f := (Equiv.prodComm V V).toEmbedding
  have h :
      ((residualSimpleThreeSeedRoster G x z).filter (fun e=>e.2=u)).map f=
      (residualSimpleThreeSeedRoster G z x).filter (fun e=>e.1=u) := by
    ext q
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨by
        rw [←residual_simple_seed_roster_reverse G x z]
        exact mem_map.mpr ⟨s,(mem_filter.mp hs).1,rfl⟩,
        (mem_filter.mp hs).2⟩
    · intro h
      obtain ⟨h,he⟩:=mem_filter.mp h
      rw [←residual_simple_seed_roster_reverse G x z] at h
      obtain ⟨s,hs,rfl⟩:=mem_map.mp h
      exact mem_map.mpr ⟨s,mem_filter.mpr ⟨hs,he⟩,rfl⟩
  simpa only [←h,card_map] using residual_simple_seed_first_pin G z x u B hB

end
end JSP960.CriticalQuery.FixedSample

