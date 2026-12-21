module

public import RemovalTerminalLawEarlyTrackingBFLRoleMovingScore
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival
open scoped BigOperators

theorem bfl_single_one_tracked (M : ℕ) (hM : 3≤M) :
    BFLBoundedWord M [.one] := by
  have hC : escapeCount [.one]=0 := by decide
  refine ⟨⟨?_,by omega,?_,?_,?_⟩,?_,Or.inl ⟨hC,by simp; omega⟩⟩
  · rintro ⟨p,r,hp,h⟩
    have H := congrArg List.length h
    simp at H
    have hc : p=[] ∧ r=[] := ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
    simp [hc.1,hc.2] at h
  · rintro ⟨p,r,h⟩
    have H := congrArg List.length h
    simp at H
    omega
  · rintro ⟨p,r,h⟩
    have H := congrArg List.length h
    simp at H
    omega
  · rintro ⟨p,r,h⟩
    have H := congrArg List.length h
    simp at H
    omega
  · rintro ⟨p,r,hp,h⟩
    have H := congrArg List.length h
    simp [fanBlock] at H
    split at H <;> omega

theorem bflPhysical_pair_exit_in_catalogue (N M : ℕ) (hM : 3≤M) (p ζ : ℕ→ℝ)
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (z : TrackingState)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (hg : ∀ e∈z.graph,e.1<e.2) (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hErr : bflSignedWeight M 1 0*ζ z.index*((N:ℝ)*(p z.index)^2) ≤
      |((allPairWedges T z.graph (canonicalEdge a.val b.val)).card:ℝ)-(N:ℝ)*(p z.index)^2|) :
    ∃ j∈bflStripCatalogue N M,1≤bflPhysicalStripScore N M p ζ j z := by
  let X := ((allPairWedges T z.graph (canonicalEdge a.val b.val)).card:ℝ)-(N:ℝ)*(p z.index)^2
  let B := bflSignedWeight M 1 0*ζ z.index*((N:ℝ)*(p z.index)^2)
  have hN : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hB : 0<B := by unfold B bflSignedWeight; positivity
  have hCat (σ : Bool) : ([LadderLetter.one],(a,b),σ)∈bflStripCatalogue N M := by
    classical
    simp [bflStripCatalogue,hab,(mem_bflTrackedWords M hM [.one]).mpr ⟨bfl_single_one_tracked M hM,by simp⟩]
  by_cases hX : 0≤X
  · refine ⟨([.one],(a,b),true),hCat true,?_⟩
    rw [bflPhysical_pair_strip_score N M p ζ a b hab T z hT hg true]
    change 1≤1*X/B
    rw [one_mul,le_div_iff₀ hB,one_mul]
    exact (abs_of_nonneg hX) ▸ hErr
  · refine ⟨([.one],(a,b),false),hCat false,?_⟩
    rw [bflPhysical_pair_strip_score N M p ζ a b hab T z hT hg false]
    change 1≤(-1)*X/B
    rw [le_div_iff₀ hB,one_mul,neg_one_mul]
    exact (abs_of_nonpos (le_of_not_ge hX)) ▸ hErr

/-- Union the actual root-pair/word/sign exit probabilities. The union
remains valid with the common guard that stops at the first good failure. -/
theorem bflPhysical_family_exit (N M : ℕ) (p ζ : ℕ→ℝ)
    (T : Finset Offer) (stop : TrackingState→Prop) (n : ℕ) (s : TrackingState)
    (R : ℝ) (hR : 0≤R)
    (hSingle : ∀ j∈bflStripCatalogue N M,
      trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
        (fun z => z.index≤n ∧ 1≤bflPhysicalStripScore N M p ζ j z) n s≤R) :
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => ∃ j∈bflStripCatalogue N M,z.index≤n ∧ 1≤bflPhysicalStripScore N M p ζ j z)
      n s ≤ (((bflTrackedWords M).card*(N*N*2):ℕ):ℝ)*R := by
  refine (trackingHit_union (bflStripCatalogue N M) T ∅ _ _ n s).trans ?_
  refine (Finset.sum_le_sum hSingle).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hR
  exact_mod_cast card_bflStripCatalogue N M

end JSP960.RemovalTerminalLaw
