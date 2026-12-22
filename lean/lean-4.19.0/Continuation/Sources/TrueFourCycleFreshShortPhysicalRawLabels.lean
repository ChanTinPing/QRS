module

public import TrueFourCycleFreshShortPhysicalChainWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

def offFreshBoundedRim (N : ℕ) (L : List ℕ) (h : ∀ v∈L, v<N) : List (Fin N) :=
  L.attach.map (fun v=>⟨v.val,h v.val v.property⟩)

theorem off_fresh_bounded_rim_readback (N : ℕ) (L : List ℕ) (h : ∀ v∈L, v<N) :
    (offFreshBoundedRim N L h).map Fin.val=L := by
  simp [offFreshBoundedRim,List.map_map,Function.comp_def]

theorem off_fresh_bounded_rim_len (N : ℕ) (L : List ℕ) (h : ∀ v∈L, v<N) :
    (offFreshBoundedRim N L h).length=L.length := by
  simp [offFreshBoundedRim]

theorem off_fresh_bounded_rim_nodup (N : ℕ) (L : List ℕ) (h : ∀ v∈L, v<N)
    (hN : L.Nodup) :
    (offFreshBoundedRim N L h).Nodup := by
  have hm : ((offFreshBoundedRim N L h).map Fin.val).Nodup := by
    rwa [off_fresh_bounded_rim_readback]
  exact List.Nodup.of_map Fin.val hm

theorem off_fresh_bounded_rim_physical_chain (N : ℕ) (G : Graph) (u : ℕ)
    (L : List ℕ) (h : ∀ v∈L, v<N)
    (hChain : L.IsChain (offFreshPhysicalLink G u)) :
    (offFreshBoundedRim N L h).IsChain
      (fun a b => offFreshPhysicalLink G u a.val b.val) := by
  apply (List.isChain_map (R:=offFreshPhysicalLink G u) Fin.val).mp
  rwa [off_fresh_bounded_rim_readback]

/-- Physical label bounds are inherited from the actual host edges,
not imposed as a new hypothesis on decoded tapes. -/
theorem off_fresh_raw_rim_host_bound {N u : ℕ} (G : Graph) (L : List ℕ)
    (hG : ∀ e∈G.toFinset,e.2<N)
    (hS : ∀ v∈L,edge u v∈G.toFinset) :
    ∀ v∈L,v<N := by
  intro v hv
  have h := hG (edge u v) (hS v hv)
  rcases le_total u v with huv|hvu
  · rwa [edge_of_le huv] at h
  · rw [edge_comm u v,edge_of_le hvu] at h
    exact hvu.trans_lt h

end
end JSP960.TrueFourCycle
