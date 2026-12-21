module

public import CriticalQueryTrueResidualSimplePathsPrefix
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def residualSimpleThreeSeedRoster (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) : Finset (V×V) :=
  ((neighbors G z).erase x).biUnion (fun u =>
    ((hostHits G u (neighbors G x)).erase z).map ⟨fun v=>(u,v),fun _ _ h=>congrArg Prod.snd h⟩)

theorem residual_simple_seed_roster_membership (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z u v : V) :
    (u,v)∈residualSimpleThreeSeedRoster G x z ↔
      u∈(neighbors G z).erase x ∧ v∈(hostHits G u (neighbors G x)).erase z := by
  unfold residualSimpleThreeSeedRoster
  simp only [mem_biUnion,mem_map,Function.Embedding.coeFn_mk,Prod.mk.injEq]
  constructor
  · rintro ⟨w,hw,y,hy,rfl,rfl⟩
    exact ⟨hw,hy⟩
  · rintro ⟨hu,hv⟩
    exact ⟨u,hu,v,hv,rfl,rfl⟩

theorem residual_simple_seed_roster_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hxz : x≠z) :
    ((residualSimpleThreeSeedRoster G x z).card:ℝ)=residualSimpleThreePaths G x z := by
  unfold residualSimpleThreePaths residualSimpleThreeSeedRoster
  rw [if_neg hxz,card_biUnion]
  · simp only [card_map,Nat.cast_sum]
  · intro u _ v _ huv
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨s,t⟩ hu hv
    obtain ⟨u',_,hu'⟩:=mem_map.mp hu
    obtain ⟨v',_,hv'⟩:=mem_map.mp hv
    exact huv ((congrArg Prod.fst hu').trans (congrArg Prod.fst hv').symm)

theorem residual_simple_seed_first_pin (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z u : V) (B : ℕ) (hB : ∀ a,a≠x → (hostHits G a (neighbors G x)).card≤B) :
    ((residualSimpleThreeSeedRoster G x z).filter (fun e=>e.1=u)).card≤B := by
  classical
  by_cases hu : u∈(neighbors G z).erase x
  · have hS : ((residualSimpleThreeSeedRoster G x z).filter (fun e=>e.1=u)).card≤
        ((hostHits G u (neighbors G x)).erase z).card := by
      refine (card_le_card (t:=((hostHits G u (neighbors G x)).erase z).map
        ⟨fun v=>(u,v),fun _ _ h=>congrArg Prod.snd h⟩) ?_).trans_eq (card_map _)
      rintro ⟨s,t⟩ h
      obtain ⟨h,hEq⟩:=mem_filter.mp h
      change s=u at hEq
      subst s
      exact mem_map.mpr ⟨t,((residual_simple_seed_roster_membership G x z u t).mp h).2,rfl⟩
    exact hS.trans ((card_le_card (erase_subset z _)).trans (hB u (mem_erase.mp hu).1))
  · have hE : ((residualSimpleThreeSeedRoster G x z).filter (fun e=>e.1=u))=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨s,t⟩ h
      obtain ⟨h,hEq⟩:=mem_filter.mp h
      change s=u at hEq
      subst s
      exact hu ((residual_simple_seed_roster_membership G x z u t).mp h).1
    simp [hE]

end
end JSP960.CriticalQuery.FixedSample

