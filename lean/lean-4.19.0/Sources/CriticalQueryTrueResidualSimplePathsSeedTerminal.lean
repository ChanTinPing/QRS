module

public import CriticalQueryTrueResidualSimplePathsSeedReverse
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem residual_simple_seed_membership_edges (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V)
    (q : V×V) :
    q∈residualSimpleThreeSeedRoster G x z ↔
      q.1≠x ∧ q.2≠z ∧ G.Adj z q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj q.2 x := by
  rcases q with ⟨u,v⟩
  rw [residual_simple_seed_roster_membership]
  simp only [neighbors,hostHits,mem_erase,mem_filter,mem_univ,true_and,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨⟨h₁,hz⟩,⟨h₂,hx,h⟩⟩
    exact ⟨h₁,h₂,hz,h,hx.symm⟩
  · rintro ⟨h₁,h₂,hz,h,hx⟩
    exact ⟨⟨h₁,hz⟩,⟨h₂,hx.symm,h⟩⟩

/-- The surviving counted seeds are literally all terminal simple
paths, not separately generated or independently resampled tests. -/
theorem residual_simple_seed_roster_live (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H≤G) (x z : V) :
    (residualSimpleThreeSeedRoster G x z).filter
      (fun q=>H.Adj z q.1 ∧ H.Adj q.1 q.2 ∧ H.Adj q.2 x)=residualSimpleThreeSeedRoster H x z := by
  ext q
  simp only [mem_filter,residual_simple_seed_membership_edges]
  constructor
  · rintro ⟨⟨h₁,h₂,_,_,_⟩,hz,h,hx⟩
    exact ⟨h₁,h₂,hz,h,hx⟩
  · rintro ⟨h₁,h₂,hz,h,hx⟩
    exact ⟨⟨h₁,h₂,hHG hz,hHG h,hHG hx⟩,hz,h,hx⟩

theorem residual_simple_seed_four_distinct (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hxz : x≠z) (q : V×V) (hq : q∈residualSimpleThreeSeedRoster G x z) :
    x≠z ∧ x≠q.1 ∧ x≠q.2 ∧ z≠q.1 ∧ z≠q.2 ∧ q.1≠q.2 := by
  obtain ⟨hx,hz,h₁,h₂,h₃⟩ := (residual_simple_seed_membership_edges G x z q).mp hq
  exact ⟨hxz,hx.symm,h₃.ne.symm,h₁.ne,hz.symm,h₂.ne⟩

end
end JSP960.CriticalQuery.FixedSample

