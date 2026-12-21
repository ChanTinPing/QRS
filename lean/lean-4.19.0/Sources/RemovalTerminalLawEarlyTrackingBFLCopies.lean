module

public import RemovalTerminalLawEarlyTrackingBFLWords
public import RemovalTerminalLawEarlyTrackingCenteredExtension
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- The finite rooted label embeddings of a canonical ladder; the two
root locations are fixed and all concrete vertices are distinct. -/
noncomputable def bflEmbeddingRoster (s : LadderState) (h : 1≤s.last)
    (N : ℕ) (a b : Fin N) : Finset (Fin (s.last+1)→Fin N) := by
  classical
  exact Finset.univ.filter (fun f => Function.Injective f ∧
    f ⟨0,by omega⟩=a ∧ f ⟨1,by omega⟩=b)

def bflVertex (s : LadderState) {N : ℕ} (f : Fin (s.last+1)→Fin N) (i : ℕ) : ℕ :=
  if h : i<s.last+1 then (f ⟨i,h⟩).val else 0

noncomputable def bflTestEdges (s : LadderState) {N : ℕ} (f : Fin (s.last+1)→Fin N) : Finset Edge :=
  s.edges.image (fun ed => canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))

theorem bflVertex_injective_restrict (s : LadderState) {N : ℕ} (f : Fin (s.last+1)→Fin N)
    (hf : Function.Injective f) (x y : ℕ) (hx : x≤s.last) (hy : y≤s.last)
    (h : bflVertex s f x=bflVertex s f y) : x=y := by
  unfold bflVertex at h
  rw [dite_eq_left (by omega : x<s.last+1),dite_eq_left (by omega : y<s.last+1)] at h
  have he := hf (Fin.ext h)
  exact congrArg Fin.val he

private theorem canonicalEdge_eq_roles (a b c d : ℕ)
    (h : canonicalEdge a b=canonicalEdge c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold canonicalEdge at h
  by_cases hab : a≤b <;> by_cases hcd : c≤d
  · left
    simpa [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using Prod.mk.inj h
  · right
    simpa [min_eq_left hab,max_eq_right hab,min_eq_right (le_of_not_ge hcd),max_eq_left (le_of_not_ge hcd)]
      using Prod.mk.inj h
  · right
    have H := Prod.mk.inj h
    simp only [min_eq_right (le_of_not_ge hab),max_eq_left (le_of_not_ge hab),
      min_eq_left hcd,max_eq_right hcd] at H
    exact ⟨H.2,H.1⟩
  · left
    have H := Prod.mk.inj h
    simp only [min_eq_right (le_of_not_ge hab),max_eq_left (le_of_not_ge hab),
      min_eq_right (le_of_not_ge hcd),max_eq_left (le_of_not_ge hcd)] at H
    exact ⟨H.2,H.1⟩

theorem bflTestEdges_card (s : LadderState) {N : ℕ} (f : Fin (s.last+1)→Fin N)
    (hs : LadderGood s) (hf : Function.Injective f) :
    (bflTestEdges s f).card=s.edges.card := by
  classical
  unfold bflTestEdges
  apply Finset.card_image_of_injOn
  intro x hx y hy hh
  have hx' := hs.2.1 x hx
  have hy' := hs.2.1 y hy
  have hx₁ := hx'.1.le.trans hx'.2
  have hy₁ := hy'.1.le.trans hy'.2
  obtain h|h := canonicalEdge_eq_roles _ _ _ _ hh
  · exact Prod.ext (bflVertex_injective_restrict s f hf _ _ hx₁ hy₁ h.1)
      (bflVertex_injective_restrict s f hf _ _ hx'.2 hy'.2 h.2)
  · have h₁ := bflVertex_injective_restrict s f hf _ _ hx₁ hy'.2 h.1
    have h₂ := bflVertex_injective_restrict s f hf _ _ hx'.2 hy₁ h.2
    omega

/-- The rooted copy count of the concrete BFL ladder in the real current
host is exactly a live tested-edge count, with no induced nonedge tests. -/
noncomputable def bflRootedCopies (s : LadderState) (h : 1≤s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) : ℕ :=
  (liveRootedExtensions (bflEmbeddingRoster s h N a b) (bflTestEdges s) g).card

theorem bflRootedCopies_mem_iff (s : LadderState) (h : 1≤s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (f : Fin (s.last+1)→Fin N) :
    f∈liveRootedExtensions (bflEmbeddingRoster s h N a b) (bflTestEdges s) g ↔
      Function.Injective f ∧ f ⟨0,by omega⟩=a ∧ f ⟨1,by omega⟩=b ∧
      ∀ e∈s.edges, canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g := by
  classical
  simp only [liveRootedExtensions,bflEmbeddingRoster,Finset.mem_filter,Finset.mem_univ,true_and]
  have he : (∀ e∈bflTestEdges s f,e∈g) ↔
      ∀ e∈s.edges, canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)∈g := by
    constructor
    · intro hu ed hed
      exact hu _ (Finset.mem_image_of_mem _ hed)
    · intro hu ed hed
      change ed∈s.edges.image (fun x => canonicalEdge (bflVertex s f x.1) (bflVertex s f x.2)) at hed
      obtain ⟨ed0,h0,heq⟩ := Finset.mem_image.mp hed
      rw [←heq]
      exact hu ed0 h0
  rw [he]
  tauto

theorem bflRootedCopies_test_edge_count (s : LadderState) (h : 1≤s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (hs : LadderGood s) :
    ∀ f ∈ liveRootedExtensions (bflEmbeddingRoster s h N a b) (bflTestEdges s) g,
      (bflTestEdges s f).card=s.edges.card := by
  intro f hf
  exact bflTestEdges_card s f hs ((bflRootedCopies_mem_iff s h N a b g f).mp hf).1

end JSP960.RemovalTerminalLaw
