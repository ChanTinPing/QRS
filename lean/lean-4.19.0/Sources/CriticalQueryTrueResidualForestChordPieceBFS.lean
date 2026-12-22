module

public import CriticalQueryTrueResidualForestChordPatternDefect
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
noncomputable section
open Classical

/-- Choose one earlier neighboring root for each noninitial piece by
shortest-walk distance. The theorem uses no random-graph input. -/
theorem forest_piece_bfs_parent {V : Type*} (G : SimpleGraph V) (r : V)
    (hConn : ∀ v,G.Reachable v r) :
    ∃ depth : V→ℕ, ∃ parent : V→V, depth r=0 ∧
      ∀ v,v≠r → G.Adj (parent v) v ∧ depth (parent v)<depth v := by
  classical
  have hEx (v : V) : ∃ n,∃ w : G.Walk v r,w.length=n := by
    obtain ⟨w⟩:=hConn v
    exact ⟨w.length,w,rfl⟩
  let depth := fun v=>Nat.find (hEx v)
  have hRoot : depth r=0 := by
    have h := Nat.find_min' (hEx r) (show ∃ w : G.Walk r r,w.length=0 from ⟨.nil,rfl⟩)
    change depth r≤0 at h
    omega
  have hStep (v : V) (hv : v≠r) :
      ∃ u,G.Adj u v ∧ depth u<depth v := by
    obtain ⟨w,hw⟩ := Nat.find_spec (hEx v)
    change w.length=depth v at hw
    generalize he : r=z at w hw hv
    cases w with
    | nil => contradiction
    | @cons v u z huv w =>
      subst z
      have h := Nat.find_min' (hEx u) (show ∃ ww : G.Walk u r,ww.length=w.length from ⟨w,rfl⟩)
      refine ⟨u,huv.symm,?_⟩
      change depth u≤w.length at h
      rw [SimpleGraph.Walk.length_cons] at hw
      omega
  let parent := fun v=>if h : v=r then r else Classical.choose (hStep v h)
  refine ⟨depth,parent,hRoot,?_⟩
  intro v hv
  simpa [parent,hv] using Classical.choose_spec (hStep v hv)
end
end JSP960.CriticalQuery.FixedSample
