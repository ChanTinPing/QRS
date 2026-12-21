module

public import TrueFourCycleNativeTerminalVariance
public import BookPrivateCavitySameMStaticObservedActualRankCarrier
public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! The exact four-cycle Boolean mask is the physical graph at the
handoff. Its Lipschitz controls therefore use true prefix degrees and
the codegree of every pair, not only still present edges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

theorem native_c4_mask_eq_sorted (n : ℕ) (g : Graph) (hG : Canonical g) :
    terminalEdgeMask (c4PhaseHost n g) = finiteTerminalGraphBool (Equiv.refl (Fin n)) g := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  unfold terminalEdgeMask finiteTerminalGraphBool
  rw [decide_eq_true_eq,decide_eq_true_eq]
  have h : Sym2.mk (a,b)∈c4PhaseHost n g ↔ adjacent g a.val b.val := by
    unfold c4PhaseHost c4PhaseSite
    simp
  rw [h]
  simp only [Equiv.refl_apply]
  constructor
  · rintro (h|h)
    · have hs : a.val≤b.val := (hG (a.val,b.val) h).le
      rwa [edge_of_le hs]
    · have hs : b.val≤a.val := (hG (b.val,a.val) h).le
      rwa [edge_comm,edge_of_le hs]
  · intro h
    rcases le_total a.val b.val with hs|hs
    · rw [edge_of_le hs] at h
      exact Or.inl h
    · rw [edge_comm,edge_of_le hs] at h
      exact Or.inr h

theorem native_c4_mask_degree (n : ℕ) (g : Graph) (hg : g.Nodup)
    (hG : Canonical g) (hB : ∀ e∈g,e.2<n) (a : Fin n) :
    observedDegree (terminalEdgeMask (c4PhaseHost n g)) a=(degree g a.val:ℝ) := by
  rw [native_c4_mask_eq_sorted n g hG]
  let A := finiteTerminalGraphBool (Equiv.refl (Fin n)) g
  have h : observedDegree A a=(graphVertexDeg A a:ℝ) := by
    unfold observedDegree graphVertexDeg
    push_cast
    rfl
  rw [h,finiteTerminalGraphBool_degree _ g hg (fun e he => ⟨hG e he,hB e he⟩)]
  rfl

theorem native_c4_mask_codegree_le_allPair
    (n : ℕ) (g : Graph) (hG : Canonical g) (a b : Fin n) (hab : a≠b) :
    (∑ c,edgeWeight (terminalEdgeMask (c4PhaseHost n g)) a c*
      edgeWeight (terminalEdgeMask (c4PhaseHost n g)) c b) ≤
      ((allPairWedges (physicalCompleteOffers n) g (edge a.val b.val)).card:ℝ) := by
  classical
  let A := finiteTerminalGraphBool (Equiv.refl (Fin n)) g
  rw [native_c4_mask_eq_sorted n g hG]
  let F := (Finset.univ : Finset (Fin n)).filter (fun c => A a c=true ∧ A c b=true)
  have hF : (∑ c,edgeWeight A a c*edgeWeight A c b)=(F.card:ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    cases ha : A a c <;> cases hb : A c b <;> simp [edgeWeight,ha,hb]
  change (∑ c,edgeWeight A a c*edgeWeight A c b)≤_
  rw [hF,allPairWedges_card_eq_commonNeighbors (physicalCompleteOffers n) (Finset.range n)
      (fun _ => mem_physicalCompleteOffers) (Finset.mem_range.mpr a.isLt)
      (Finset.mem_range.mpr b.isLt) (fun h => hab (Fin.ext h))]
  have hSub : F.map (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ)⊆
      commonNeighbors (Finset.range n) {a.val,b.val} (fun u v => edge u v∈g) := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    have hC := (Finset.mem_filter.mp hc).2
    have hne1 : c≠a := fun h => by
      have h' := hC.1
      rw [h] at h'
      change finiteTerminalGraphBool (Equiv.refl (Fin n)) g _ _=true at h'
      rw [finiteTerminalGraphBool_loopless _ g hG] at h'
      contradiction
    have hne2 : c≠b := fun h => by
      have h' := hC.2
      rw [h] at h'
      change finiteTerminalGraphBool (Equiv.refl (Fin n)) g _ _=true at h'
      rw [finiteTerminalGraphBool_loopless _ g hG] at h'
      contradiction
    have hAc : edge a.val c.val∈g := of_decide_eq_true hC.1
    have hBc : edge b.val c.val∈g := by
      rw [edge_comm]
      exact of_decide_eq_true hC.2
    simp [commonNeighbors,Finset.mem_range,c.isLt,show c.val≠a.val from fun h => hne1 (Fin.ext h),
      show c.val≠b.val from fun h => hne2 (Fin.ext h),hAc,hBc]
  have h := Finset.card_le_card hSub
  rw [Finset.card_map] at h
  exact_mod_cast h

theorem native_c4_geometry_of_physical_counts (n : ℕ) (g : Graph) (hg : g.Nodup)
    (hG : Canonical g) (hB : ∀ e∈g,e.2<n)
    (hD : ∀ a : Fin n,(degree g a.val:ℝ)≤(n:ℝ)^(101/200:ℝ))
    (hQ : ∀ a b : Fin n,a≠b →
      ((allPairWedges (physicalCompleteOffers n) g (edge a.val b.val)).card:ℝ)≤(n:ℝ)^(1/200:ℝ)) :
    NativeTerminalC4Geometry n g := by
  constructor
  · intro a
    rw [native_c4_mask_degree n g hg hG hB]
    exact hD a
  · intro a b hab
    exact (native_c4_mask_codegree_le_allPair n g hG a b hab).trans (hQ a b hab)

end
end JSP960.TrueFourCycle

