module

public import TrueFourCycleNativeInitialRawBraceCover
@[expose] public section

/-! Sum the actual stopped initial brace over all pivot types
on one fixed cut graph. Each finite code is eligible for ONE
mark and contributes exactly one physical clock-factorial
price. The separate host-prefix spread stage uses this bound
conditionally, without any ratio to the preplant probability. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

theorem finite_clock_cover_with_only_one_decoded_mark
    {I J Q : Type*} [Fintype I] [Fintype J] [MeasurableSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ]
    (E : I→Set Q) (C : J→Set Q) (key : J→Option I)
    (h : ∀ i z,z∈E i → ∃ j,key j=some i ∧ z∈C j) :
    (∑ i,(μ (E i)).toReal)≤∑ j,(μ (C j)).toReal := by
  classical
  let T (i : I) := Finset.univ.filter (fun j=>key j=some i)
  have hI (i : I) : E i⊆⋃ j∈T i,C j := by
    intro z hz
    obtain ⟨j,hj,hJ⟩ := h i z hz
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hJ⟩⟩
  calc
    _ ≤ ∑ i,∑ j∈T i,(μ (C j)).toReal := Finset.sum_le_sum (fun i _=>
      (measureReal_mono (hI i)).trans (measureReal_biUnion_finset_le _ _))
    _ ≤ _ := by
      simp only [T,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      cases he : key j with
      | none => simp [he]
      | some i =>
        rw [Finset.sum_eq_single i]
        · simp [he]
        · intro b _ hn; simp [he,Ne.symm hn]
        · simp

set_option maxHeartbeats 6200000 in
theorem fixed_host_actual_stopped_initial_brace_mass_sum
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (num : EffectiveScopedBase g os B ban≃Fin d) (q : ℕ) (hRoom : q+q≤B)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0)
    (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (r₀ r₁ r₂ : Root) (t₀ t₁ t₂ : ℝ)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (Dmax : ℕ) (hDm : 0<Dmax)
    (hWidth : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hw).offers e).card≤Dmax)
    (D : ℝ) (hD : 65536≤D)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) :
    let a : Call Root g os B := rootCall r₀ {e₀}
    let b : Call Root g os B := rootCall r₁ {e₁}
    let c : Call Root g os B := rootCall r₂ {e₂}
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let E (i : Fin d) : Set (ScopeKeys g os B ban Bool→ℝ) :=
      {x | Function.Injective x ∧ (∀ w,x w∈Icc (0:ℝ) 1) ∧
        (∀ s : EffectiveScopedBase g os B ban→Bool,
          ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl a) t₀) ∧
        (∀ s : EffectiveScopedBase g os B ban→Bool,
          ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl b) t₁) ∧
        activePassiveBrace i (routedBraceScore ban num q a t₀) (routedBraceScore ban num q b t₁)
          (routedBraceScore ban num q c t₂) (ordinalMasterTape num x)≠0}
    let α := 48*paidWindowMass D 1
    (∑ i,((PriorityClockLaw.clockMeasure clockMeasure) (E i)).toReal)≤
      ∑ k : Fin (q+1),(4*5^L*(3*L+2)*(3*Dmax)^k.val : ℕ) *
        (D^3*((L+k.val+1:ℕ):ℝ)^3*(α^(L+k.val)/((L+k.val).factorial:ℝ))) := by
  classical
  intro a b c cat next key E α
  let Q := ScopeKeys g os B ban Bool→ℝ
  let I := Fin d
  let Code (k : Fin (q+1)) := EffectiveInitialMarkedCodes g os B ban v vs k.val
  letI (j : Fin L) :
      Fintype (optionalNamedSite (actualDirectionalHostTags (g:=g) v vs j)) := Fintype.ofFinite _
  letI : Fintype (namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs)) :=
    inferInstanceAs (Fintype (∀ j : Fin L,optionalNamedSite (actualDirectionalHostTags (g:=g) v vs j)))
  letI (k : Fin (q+1)) : Fintype (Code k) := by
    unfold Code EffectiveInitialMarkedCodes
    infer_instance
  let idx := Σ k : Fin (q+1),Code k
  let μ : Measure Q := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let mp (z : idx) := (decodeInitialPivotType ban v vs z.1.val τ z.2).map num
  let cover (z : idx) : Set Q :=
    match mp z with
    | none => ∅
    | some i => chargedInitialDecodedEvent ban v vs τ e₀ z.2 num i q
  let price (k : Fin (q+1)) := D^3*((L+k.val+1:ℕ):ℝ)^3*(α^(L+k.val)/((L+k.val).factorial:ℝ))
  have hOne (i : Fin d) (z : Q) (hz : z∈E i) : ∃ j,mp j=some i ∧ z∈cover j := by
    obtain ⟨k,j,hj,hx⟩ := actual_effective_initial_raw_brace_charged_code_cover hinit ban
      v vs hv hLength τ hτ hBan z hz.1 hz.2.1 num i q hRoom e₀ e₁ e₂ hE₀ hE₁ hE₂
      r₀ r₁ r₂ t₀ t₁ t₂ hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
    have hj' : mp ⟨k,j⟩=some i := by simp [mp,hj]
    exact ⟨⟨k,j⟩,hj',by simpa [cover,hj'] using hx⟩
  have hA := finite_clock_cover_with_only_one_decoded_mark μ E cover mp hOne
  refine hA.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro k _
  have hα : 0<α := (actual_initial_chart_clock_parameter hD).1
  have hD₀ : 0<D := by linarith
  have h0 : 0≤price k := mul_nonneg (mul_nonneg (pow_nonneg hD₀.le _) (by positivity))
    (div_nonneg (pow_nonneg hα.le _) (by positivity))
  have hCodes : Fintype.card (Code k)≤4*5^L*(3*L+2)*(3*Dmax)^k.val := by
    rw [←Nat.card_eq_fintype_card]
    exact actual_initial_marked_code_count (B:=B) ban v vs hv hLength k.val Dmax hw hWidth hDm
  calc
    _ ≤ ∑ _j : Code k,price k := by
      apply Finset.sum_le_sum
      intro j _
      cases hM : mp ⟨k,j⟩ with
      | none => simpa [cover,hM] using h0
      | some i =>
        simpa [cover,hM,μ,price,α] using charged_initial_decoded_code_mass ban v vs τ e₀ j q num i hw D hD hC hS
    _ = (Fintype.card (Code k):ℝ)*price k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCodes) h0

end
end JSP960.TrueFourCycle

