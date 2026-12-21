module

public import RemovalTerminalLawEarlyTrackingBFLOuterCopies
public import RemovalTerminalLawEarlyTrackingExtensionNoise
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def bflOuterPinnedCopies (s : LadderState) (y N : ℕ) (rho : ℕ→Fin N)
    (g : Graph) (ed target : Edge) : Finset (Fin (s.last+1)→Fin N) := by
  classical
  exact (liveRootedExtensions (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g).filter
    fun f => canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2)=target

theorem bflOuter_incidence_eq_pin_sum (s : LadderState) (hsg : LadderGood s)
    (y N : ℕ) (rho : ℕ→Fin N) (g : Graph) (target : Edge) :
    rootedIncidence (bflOuterEmbeddingRoster s y N rho) (bflOuterTestEdges s y) g target =
      ∑ ed ∈ bflOuterEdges s y, (bflOuterPinnedCopies s y N rho g ed target).card := by
  classical
  let R := bflOuterEmbeddingRoster s y N rho
  let S := bflOuterTestEdges s y (N:=N)
  let E := bflOuterEdges s y
  let P := fun ed => bflOuterPinnedCopies s y N rho g ed target
  have hU : (liveRootedExtensions R S g).filter (fun f => target∈S f) = E.biUnion P := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_biUnion,P,bflOuterPinnedCopies]
    constructor
    · rintro ⟨hf,ht⟩
      obtain ⟨ed,he,ht⟩ := Finset.mem_image.mp ht
      exact ⟨ed,he,hf,ht⟩
    · rintro ⟨ed,he,hf,ht⟩
      exact ⟨hf,Finset.mem_image.mpr ⟨ed,he,ht⟩⟩
  have hD : (E : Set Edge).PairwiseDisjoint P := by
    intro ed hed ed' hed' hdiff
    change Disjoint (P ed) (P ed')
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨hf,hE⟩ := Finset.mem_filter.mp hf
    obtain ⟨_,hE'⟩ := Finset.mem_filter.mp hf'
    have hi : (E : Set Edge).InjOn (fun e => canonicalEdge (bflVertex s f e.1) (bflVertex s f e.2)) := by
      apply Finset.card_image_iff.mp
      exact bflOuter_live_test_card s hsg y N rho g f hf
    exact hdiff (hi hed hed' (hE.trans hE'.symm))
  change ((liveRootedExtensions R S g).filter (fun f => target∈S f)).card = ∑ ed ∈ E, (P ed).card
  rw [hU,Finset.card_biUnion hD]

/-- At least one new vertex is pinned by every tested outer edge. -/
theorem outer_pin_free_nonempty (s : LadderState) (y : ℕ) (ed : Edge)
    (he : ed∈bflOuterEdges s y) :
    (({ed.1,ed.2} : Finset ℕ)∩bflOuterFree s.last y).Nonempty := by
  rcases (Finset.mem_filter.mp he).2 with H|H
  · exact ⟨ed.1,Finset.mem_inter.mpr ⟨by simp,H⟩⟩
  · exact ⟨ed.2,Finset.mem_inter.mpr ⟨by simp,H⟩⟩

/-- A fixed nonempty subextension has scale at least the corresponding
power of the full balanced scale. The integer-power version avoids any
nonintegral exponent on graph size or density. -/
theorem balancedScale_pow_lower (n p : ℝ) (hn : 0≤n) (hp : 0≤p) (hp' : p≤1)
    (m e r h : ℕ) (hbal : m*h≤e*r) :
    (n^m*p^e)^r ≤ (n^r*p^h)^m := by
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  have hPow : p^(h*m) ≥ p^(e*r) := by
    exact pow_le_pow_of_le_one hp hp' (by simpa only [Nat.mul_comm h m] using hbal)
  rw [Nat.mul_comm r m]
  exact mul_le_mul_of_nonneg_left hPow (pow_nonneg hn _)

theorem bflOuter_pin_scale_pow_lower
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (t : LadderState) (ht : ladderRun emptyLadder w=some t) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,t.last)∈t.edges)
    (hye : w[y-1]?≠some .escape) (n p : ℝ) (hn : 0≤n) (hp : 0≤p) (hp' : p≤1)
    (ed : Edge) :
    let U := bflOuterFree t.last y
    let E := bflOuterEdges t y
    let F := ({ed.1,ed.2} : Finset ℕ)∩U
    let E₀ := selectedInside (bflOuterRoots t.last y∪F) E
    (n^U.card*p^E.card)^F.card ≤ (n^F.card*p^E₀.card)^U.card := by
  exact balancedScale_pow_lower n p hn hp hp' _ _ _ _
    (bfl_outer_backward_balanced M hM w t ht hB hmax y hy hye _ Finset.inter_subset_right)

end JSP960.RemovalTerminalLaw
