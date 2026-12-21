module

public import BookPrivateCavityBFLForwardSideOverlapCutoff
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

def ForwardSideFan.imageTests {k : ℕ} (F : ForwardSideFan k) (f : ℕ→ℕ) : Finset Edge :=
  F.edges.image (fun e => canonicalEdge (f e.1) (f e.2))

theorem ForwardSideFan.edges_sorted {k : ℕ} (F : ForwardSideFan k) (e : Edge)
    (he : e∈F.edges) : e.1≤e.2 := by
  have eSorted (u v : ℕ) : (edge u v).1 ≤ (edge u v).2 :=
    (min_le_left _ _).trans (le_max_left _ _)
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact eSorted _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact eSorted _ _
  · obtain rfl := Finset.mem_singleton.mp h
    exact eSorted _ _

theorem ForwardSideFan.imageTests_injOn {k : ℕ} (F : ForwardSideFan k) (f : ℕ→ℕ)
    (hf : Set.InjOn f (F.vertices Finset.univ)) :
    Set.InjOn (fun e : Edge => canonicalEdge (f e.1) (f e.2)) F.edges := by
  intro a ha b hb he
  have ha' := F.edge_endpoints a ha
  have hb' := F.edge_endpoints b hb
  have h := edge_eq_iff.mp (show edge (f a.1) (f a.2) = edge (f b.1) (f b.2) from he)
  rcases h with h|h
  · exact Prod.ext (hf ha'.1 hb'.1 h.1) (hf ha'.2 hb'.2 h.2)
  · have h1 := hf ha'.1 hb'.2 h.1
    have h2 := hf ha'.2 hb'.1 h.2
    have hA := F.edges_sorted a ha
    have hB := F.edges_sorted b hb
    have hB' : b.1=b.2 := by omega
    exact Prod.ext (h1.trans hB'.symm) (h2.trans hB')

theorem ForwardSideFan.imageTests_inter_eq {k : ℕ} (F : ForwardSideFan k)
    (f : ℕ→ℕ) (E : Finset Edge) :
    F.imageTests f ∩ E = (F.oldTests f E).image (fun e => canonicalEdge (f e.1) (f e.2)) := by
  ext e
  simp only [ForwardSideFan.imageTests,ForwardSideFan.oldTests,Finset.mem_inter,Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hE⟩
    exact ⟨a,⟨ha,hE⟩,rfl⟩
  · rintro ⟨a,⟨ha,hE⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hE⟩

theorem ForwardSideFan.imageTests_difference_card {k : ℕ} (F : ForwardSideFan k)
    (f : ℕ→ℕ) (hf : Set.InjOn f (F.vertices Finset.univ)) (E : Finset Edge) :
    (F.imageTests f \ E).card = F.edges.card - (F.oldTests f E).card := by
  have h := Finset.card_sdiff_add_card_inter (F.imageTests f) E
  have hA : (F.imageTests f).card = F.edges.card :=
    Finset.card_image_of_injOn (F.imageTests_injOn f hf)
  have hB : (F.imageTests f ∩ E).card = (F.oldTests f E).card := by
    rw [F.imageTests_inter_eq f E,Finset.card_image_of_injOn]
    exact (F.imageTests_injOn f hf).mono (Finset.filter_subset _ _)
  omega

/-- Numeric scale bound directly in terms of actual newly tested image
edges under the union of all previous copies. -/
theorem ForwardSideFan.imageTests_moment_scale {k : ℕ} (F : ForwardSideFan k)
    (I : Finset ℕ) (hI : F.RootCompatible I) (f : ℕ→ℕ)
    (hf : Set.InjOn f (F.vertices Finset.univ))
    (V : Finset ℕ) (E : Finset Edge) (hE : ∀ e∈E,e.1∈V ∧ e.2∈V)
    (hA : (F.oldSlots f V).Nonempty)
    (M : ℕ) (hM : 3≤M) (hK : k+1=M-1)
    {N p : ℝ} (hN : 1≤N) (hp : N^(-(1/2:ℝ)+1/(M:ℝ))≤p) (hp1 : p≤1) :
    N^(k+1-(F.oldSlots f V).card)*p^(F.imageTests f \ E).card ≤
      (N^(k+1)*p^F.edges.card)/N^(2/(M:ℝ)) := by
  rw [F.imageTests_difference_card f hf E]
  exact F.uniform_overlap_scale_at_cutoff I hI _ hA _ (F.oldTests_subset_exposed I hI f V E hE)
    M hM hK hN hp hp1

end JSP960.BookPrivateCavity

