module

public import BookJointSurvivalAllPairDrift
public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! Actual complete-start pool reference, and the bottleneck created
by stopping at the first deviation rather than assuming all-pair
boundedness on arbitrary histories. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.AllPairPool
open scoped BigOperators
noncomputable section

theorem physical_complete_allPair_card {n : ℕ} {e : Edge} (he : e ∈ physicalCompleteEdges n) :
    (allPairWedges (physicalCompleteOffers n) (physicalCompleteGraph n) e).card = n-2 := by
  rcases e with ⟨u,v⟩
  obtain ⟨hUV,hvN⟩ := mem_physicalCompleteEdges.mp he
  have huN : u < n := hUV.trans hvN
  have hEq : edge u v = (u,v) := by unfold edge; simp [min_eq_left hUV.le,max_eq_right hUV.le]
  rw [←hEq,allPairWedges_card_eq_commonNeighbors (physicalCompleteOffers n) (Finset.range n)
    (fun t => mem_physicalCompleteOffers) (Finset.mem_range.mpr huN) (Finset.mem_range.mpr hvN) hUV.ne]
  let U := Finset.range n
  have h : commonNeighbors U {u,v} (fun x y => edge x y ∈ physicalCompleteGraph n) = (U \ {u,v}) := by
    ext x
    simp only [commonNeighbors,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · exact fun hx => ⟨hx.1,hx.2.1⟩
    · rintro ⟨hxU,hxN⟩
      refine ⟨hxU,hxN,?_⟩
      intro z hz
      have hZ : z < n := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hX : x < n := Finset.mem_range.mp hxU
      have hZX : z ≠ x := fun h => hxN (h ▸ hz)
      exact physicalCompleteGraph_pair n ⟨z,hZ⟩ ⟨x,hX⟩ (fun h => hZX (congrArg Fin.val h))
  have hS : ({u,v}:Finset ℕ) ⊆ U := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
  rw [show Finset.range n=U from rfl,h,Finset.card_sdiff_of_subset hS]
  simp [U,Finset.card_pair hUV.ne]

def commonPrefixDensity (n i : ℕ) : ℝ := wheelCutMass (lowerCommonM₀ n) i/lowerCommonM₀ n

def canonicalAllPairBad (n : ℕ) (b : ℝ) (i : ℕ) (G : Graph) : Prop :=
  ∃ e ∈ physicalCompleteEdges n, i ≤ lowerCommonSteps n ∧
    (n:ℝ)^(1-b) ≤
      |((allPairWedges (physicalCompleteOffers n) G e).card:ℝ)/(commonPrefixDensity n i)^2 -
        ((allPairWedges (physicalCompleteOffers n) (physicalCompleteGraph n) e).card:ℝ)|

theorem allPair_cap_before_bad {n i : ℕ} {b : ℝ} {G : Graph} (hb : 0 ≤ b)
    (hn : 1 ≤ n) (hi : i ≤ lowerCommonSteps n) (hp : 0 < commonPrefixDensity n i)
    (hgood : ¬canonicalAllPairBad n b i G) {e : Edge} (he : e ∈ physicalCompleteEdges n) :
    ((allPairWedges (physicalCompleteOffers n) G e).card:ℝ) ≤
      2*wheelCutDensity n (lowerCommonM₀ n) i := by
  have hq : (n:ℝ)^(1-b) ≤ (n:ℝ) := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hn1 (show 1-b ≤ (1:ℝ) by linarith))
  have hi0 : ((allPairWedges (physicalCompleteOffers n) (physicalCompleteGraph n) e).card:ℝ) ≤ n := by
    rw [physical_complete_allPair_card he]
    exact_mod_cast Nat.sub_le n 2
  have hh : ¬(n:ℝ)^(1-b) ≤
       |((allPairWedges (physicalCompleteOffers n) G e).card:ℝ)/(commonPrefixDensity n i)^2 -
        ((allPairWedges (physicalCompleteOffers n) (physicalCompleteGraph n) e).card:ℝ)| :=
    fun h => hgood ⟨e,he,hi,h⟩
  have h1 := (abs_lt.mp (lt_of_not_ge hh)).2
  have h2 : ((allPairWedges (physicalCompleteOffers n) G e).card:ℝ)/(commonPrefixDensity n i)^2 ≤ 2*n := by linarith
  have h3 := (div_le_iff₀ (pow_pos hp 2)).mp h2
  exact h3.trans_eq (by unfold wheelCutDensity commonPrefixDensity; ring)

end
end JSP960.BookJointSurvival.Timeline
