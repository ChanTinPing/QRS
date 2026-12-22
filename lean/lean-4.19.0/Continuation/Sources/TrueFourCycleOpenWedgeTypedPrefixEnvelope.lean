module

public import TrueFourCycleNativeLateTypedChartAnneal
public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! A genuine prefix spread envelope with dependent real mark and
suffix types. All metadata except the remaining occurrence word
is charged in the fixed finite chart code. The final occurrence
is evaluated after decoding the word and contributes no ambient
summation factor. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Decode on the augmented geometric support, but charge only real prefix edges. -/
def decodedOpenWedgeChartPrefixGate
    {I : Type*} (host : I→Graph) (good : I→Bool)
    {n b C : ℕ} (seed : Finset Edge) (seen : Finset ℕ) (fake : Edge)
    (code : CappedShapeCode n seed.card b 0 1 C) (x : I) : Bool :=
  match decodeCappedShape seed seen code with
  | none => false
  | some (_,_,X) =>
    decide (X.card=seed.card+1+2*(b+1) ∧ fake∈X) && bareSeed host good (X.erase fake) x

theorem decode_capped_shape_contains_seed
    {n r b j k C : ℕ}
    (seed : Finset Edge) (seen : Finset ℕ) (code : CappedShapeCode n r b j k C)
    (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge)
    (h : decodeCappedShape seed seen code=some (F,marks,X)) : seed⊆X := by
  classical
  rcases code with ⟨old,z,pivot,refs⟩
  unfold decodeCappedShape at h
  dsimp only at h
  cases hOld : decodeParameterizedShape seed seen old with
  | none => simp [hOld] at h
  | some D =>
    rcases D with ⟨G,Y,M⟩
    simp [hOld] at h
    rw [←h.2.2]
    intro e he
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    unfold LabelledPlane.decodedScaffold
    exact Finset.mem_union_left _ (Finset.mem_union_left _ he)

theorem decoded_open_wedge_gate_of_augmented_support
    {I : Type*} (host : I→Graph) (good : I→Bool)
    {n b C : ℕ} (seed : Finset Edge) (seen : Finset ℕ) (fake : Edge)
    (code : CappedShapeCode n seed.card b 0 1 C) (x : I)
    (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge)
    (hCode : decodeCappedShape seed seen code=some (F,marks,X))
    (hCard : X.card=seed.card+1+2*(b+1)) (hFake : fake∈X)
    (hX : X⊆insert fake (host x).toFinset) (hGood : good x=true) :
    decodedOpenWedgeChartPrefixGate host good seed seen fake code x=true := by
  have hR : X.erase fake⊆(host x).toFinset := by
    intro e he
    have hh := Finset.mem_erase.mp he
    exact (Finset.mem_insert.mp (hX hh.2)).resolve_left hh.1
  simp [decodedOpenWedgeChartPrefixGate,hCode,hCard,hFake,bareSeed,hR,hGood]

set_option maxHeartbeats 2300000 in
theorem actual_prefix_typed_marked_suffix_envelope_erase_fake
    (all : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop) (cap steps : ℕ)
    {n m₀ δ ell : ℝ} (hn : 0<n) (hm : 0<m₀-3*(steps:ℝ))
    (hδ : 0≤δ) (hEll : 0≤ell)
    (hTrack : InducedSpreadTracker all good cap steps n m₀ δ ell)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSmall : inducedSpreadLoss cap n ((m₀-3*(steps:ℝ))/m₀) δ ell≤1)
    (N b C : ℕ) (seed : Finset Edge) (seen : Finset ℕ) (fake : Edge)
    (hCap : seed.card+1+2*(b+1)-1≤cap)
    (K : Type*) [Fintype K]
    {I W X : PrefixTrace steps→Type*} [∀ h,Fintype (I h)] [∀ h,DecidableEq (W h)]
    [∀ h,MeasurableSpace (X h)]
    (clock : ∀ h,Measure (X h)) (hFinite : ∀ h,IsFiniteMeasure (clock h))
    (event : (h : PrefixTrace steps)→I h→Set (X h))
    (D s : ℕ) (price : ℝ) (hPrice : 0≤price) :
    let Q := prefixLaw all steps g
    let Code := CappedShapeCode N seed.card b 0 1 C
    let ok : Code→PrefixTrace steps→Bool := decodedOpenWedgeChartPrefixGate (host g) (fun h=>decide (traceGood good 0 g h)) seed seen fake
    ∀ (S : Code×K→(h : PrefixTrace steps)→Finset (W h))
      (covers : Code×K→(h : PrefixTrace steps)→W h→Set (X h))
      (mark : Code×K→(h : PrefixTrace steps)→W h→Option (I h)),
      (∀ j h,(S j h).card≤(3*D)^s) →
      (∀ h,h∈Q.outcomes→∀ i,∀ x∈event h i,∃ j,∃ w,
        w∈S j h ∧ mark j h w=some i ∧ x∈covers j h w) →
      (∀ j h w,∀ x∈covers j h w,ok j.1 h=true) →
      (∀ j h,h∈Q.outcomes → ok j.1 h=true→
        ∀ w∈S j h,(clock h (covers j h w)).toReal≤price) →
      (∑ h∈Q.outcomes,Q.weight h*(∑ i : I h,(clock h (event h i)).toReal))≤
        ((N*(27^3*N)^b*(27^C*(2*(seed.card+b+2))^(2*C+3)):ℕ):ℝ) *
          ((paddedPrefixDensity cap steps n m₀ δ ell)^(seed.card+1+2*(b+1)-1)*
            ((Fintype.card K:ℝ)*((((3*D)^s:ℕ):ℝ)*price))) := by
  classical
  intro Q Code ok S covers mark hS hCover hOK hMass
  let count : ℕ := (3*D)^s
  have hOuter := @dependent_marked_prefix_finite_chart_mass (PrefixTrace steps) (Code×K)
    (inferInstance) I W X (by assumption) (by assumption) (by assumption)
    Q clock hFinite event (fun (j : Code×K) h=>ok j.1 h) S (fun _=>count)
    hS covers mark (fun _=>price) (fun _=>hPrice) hCover hOK hMass
  let ρ := paddedPrefixDensity cap steps n m₀ δ ell
  have hρ : 0≤ρ := by
    have hm₀ : 0<m₀ := by linarith only [hm,Nat.cast_nonneg (α:=ℝ) steps]
    unfold ρ paddedPrefixDensity
    positivity
  have hSP (c : Code) : prob Q (ok c)≤ρ^(seed.card+1+2*(b+1)-1) := by
    cases hDecode : decodeCappedShape seed seen c with
    | none =>
      have hEq : ok c=fun _=>false := by funext w; simp [ok,decodedOpenWedgeChartPrefixGate,hDecode]
      rw [hEq]
      simp [prob,bit,pow_nonneg hρ]
    | some decoded =>
      rcases decoded with ⟨F,marks,X⟩
      by_cases hSize : X.card=seed.card+1+2*(b+1) ∧ fake∈X
      · have hEq : ok c=bareSeed (host g) (fun w=>decide (traceGood good 0 g w)) (X.erase fake) := by
          funext w
          simp [ok,decodedOpenWedgeChartPrefixGate,hDecode,hSize]
        have hCard : (X.erase fake).card=seed.card+1+2*(b+1)-1 := by
          rw [Finset.card_erase_of_mem hSize.2,hSize.1]
        rw [hEq,←hCard]
        exact prefix_induced_spread_padded all g good cap steps hn hm hδ hEll hTrack hCanon hSmall
          (X.erase fake) (hCard ▸ hCap)
      · have hEq : ok c=fun _=>false := by
          funext w
          simp [ok,decodedOpenWedgeChartPrefixGate,hDecode,hSize]
        rw [hEq]
        simp [prob,bit,pow_nonneg hρ]
  have hC : Fintype.card Code≤N*(27^3*N)^b*(27^C*(2*(seed.card+b+2))^(2*C+3)) := by
    simpa [Code] using capped_entropy_polynomial_le N seed.card b 0 1 C 1 (by decide) (by decide)
  have hBound : (∑ j : Code×K,prob Q (ok j.1)*((count:ℝ)*price))≤
      (Fintype.card Code:ℝ)*(Fintype.card K:ℝ)*
        (ρ^(seed.card+1+2*(b+1)-1)*((count:ℝ)*price)) := by
    calc
      _ ≤ ∑ _ : Code×K,ρ^(seed.card+1+2*(b+1)-1)*((count:ℝ)*price) :=
        Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hSP j.1) (by positivity))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  refine hOuter.trans (hBound.trans ?_)
  have hCC : (Fintype.card Code:ℝ)≤((N*(27^3*N)^b*(27^C*(2*(seed.card+b+2))^(2*C+3)):ℕ):ℝ) := by
    exact_mod_cast hC
  calc
    _ = (Fintype.card Code:ℝ)*(ρ^(seed.card+1+2*(b+1)-1)*((Fintype.card K:ℝ)*((count:ℝ)*price))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCC (by positivity)

#print axioms decode_capped_shape_contains_seed
end
end JSP960.TrueFourCycle
