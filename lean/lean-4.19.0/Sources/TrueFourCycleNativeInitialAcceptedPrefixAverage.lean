module

public import TrueFourCycleNativeInitialFixedHostActualBound
public import TrueFourCyclePreplantedDiagnosticSpread
@[expose] public section

/-! Count the genuinely named initial defects before averaging:
for a fixed rooted triangle, only the (L-1) interior labels
of its open link and the pair of already named endpoints of
the extra edge are free. This does not count the genuine
future effective private words, already paid conditionally. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev ValidAnchoredInitialLink (N L v a b : ℕ) :=
  {xs : AnchoredCutLink N L a b // ∀ i,v≠xs.val i}

def InitialAdditionalEdgeTemplates (N L v a b : ℕ) :=
  Σ xs : ValidAnchoredInitialLink N L v a b,
    {f : ↥(initialExtraNamedPairs v xs.val.val) // f.val∉conePathCore v xs.val.val}

instance finiteAnchoredCutLink (N L a b : ℕ) : Finite (AnchoredCutLink N L a b) :=
  Finite.of_injective _ (anchored_cut_link_interior_injective N L a b)

theorem initial_additional_edge_template_card (N L v a b : ℕ) :
    Nat.card (InitialAdditionalEdgeTemplates N L v a b)≤N^(L-1)*(L+2)^2 := by
  classical
  let X := ValidAnchoredInitialLink N L v a b
  letI : Fintype X := Fintype.ofFinite _
  let Y (u : X) := {f : ↥(initialExtraNamedPairs v u.val.val) // f.val∉conePathCore v u.val.val}
  letI (u : X) : Fintype (Y u) := Fintype.ofFinite _
  have hX : Fintype.card X≤N^(L-1) := by
    have h := Nat.card_le_card_of_injective (fun u : X=>u.val) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card] using h.trans (anchored_cut_link_card_bound N L a b)
  have hY (u : X) : Fintype.card (Y u)≤(L+2)^2 := by
    have h := Nat.card_le_card_of_injective (fun y : Y u=>y.val) Subtype.val_injective
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h
    exact h.trans (initial_extra_named_pairs_card v u.val.val u.property)
  change Nat.card (Σ x : X,Y x)≤_
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : X,(L+2)^2 := Finset.sum_le_sum (fun x _=>hY x)
    _ = Fintype.card X*(L+2)^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hX

def initial_extra_template_edges {N L v a b : ℕ} (c : InitialAdditionalEdgeTemplates N L v a b) :
    Finset Edge :=
  preplantedPathPlusDiagnostic v c.1.val.val ∅ c.2.val.val

set_option maxHeartbeats 3500000 in
theorem actual_prefix_weighted_initial_stopped_mass
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (cap steps : ℕ)
    {n m₀ δ ell : ℝ} (hn : 0<n) (hm : 0<m₀-3*(steps:ℝ))
    (hδ : 0≤δ) (hEll : 0≤ell)
    (hTracker : InducedSpreadTracker T good cap steps n m₀ δ ell)
    (hCanonical : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (N L v a b : ℕ) (hL : 2≤L) (hCap : 3+2*(L-1)+2≤cap)
    [Fintype (InitialAdditionalEdgeTemplates N L v a b)]
    (mass : InitialAdditionalEdgeTemplates N L v a b→PrefixTrace steps→ℝ)
    (price : ℝ) (hPrice : 0≤price) :
    let P := prefixLaw T steps g
    let ok (c : InitialAdditionalEdgeTemplates N L v a b) :=
      bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (initial_extra_template_edges c)
    (∀ c w,w∈P.outcomes → ok c w=false → mass c w=0) →
    (∀ c w,w∈P.outcomes → ok c w=true → mass c w≤price) →
    (∑ c,∑ w∈P.outcomes,P.weight w*mass c w)≤
      ((N^(L-1)*(L+2)^2:ℕ):ℝ) *
        ((paddedPrefixDensity cap steps n m₀ δ ell)^(3+2*(L-1)+2)*price) := by
  classical
  intro P ok hZero hMass
  have hS (c : InitialAdditionalEdgeTemplates N L v a b) :
      prob P (ok c)≤(paddedPrefixDensity cap steps n m₀ δ ell)^(3+2*(L-1)+2) := by
    exact (accepted_prefix_preplanted_path_diagnostic_spread T g good cap steps hn hm
      hδ hEll hTracker hCanonical hSmall v c.1.val.val c.1.property hL
      (outside:=∅) (f:=c.2.val.val) (b:=0) (Finset.disjoint_empty_right _) (by simp)
      (by simpa using c.2.property) (by simpa using hCap))
  have hCard : Fintype.card (InitialAdditionalEdgeTemplates N L v a b)≤N^(L-1)*(L+2)^2 := by
    rw [←Nat.card_eq_fintype_card]
    exact initial_additional_edge_template_card N L v a b
  have hρ : 0≤paddedPrefixDensity cap steps n m₀ δ ell := by
    unfold paddedPrefixDensity
    have hm₀ : 0<m₀ := by
      have hx : (0:ℝ)≤(steps:ℝ) := by positivity
      linarith
    positivity
  calc
    _ ≤ ∑ c,prob P (ok c)*price := by
      apply Finset.sum_le_sum
      intro c _
      unfold prob
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro w hw
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg w hw)
      cases he : ok c w with
      | false => simp [he,bit,hZero c w hw he]
      | true => simpa [he,bit] using hMass c w hw he
    _ ≤ ∑ _ : InitialAdditionalEdgeTemplates N L v a b,
        (paddedPrefixDensity cap steps n m₀ δ ell)^(3+2*(L-1)+2)*price :=
      Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_right (hS c) hPrice)
    _ = (Fintype.card (InitialAdditionalEdgeTemplates N L v a b):ℝ) *
      ((paddedPrefixDensity cap steps n m₀ δ ell)^(3+2*(L-1)+2)*price) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
      (mul_nonneg (pow_nonneg hρ _) hPrice)

end
end JSP960.TrueFourCycle

