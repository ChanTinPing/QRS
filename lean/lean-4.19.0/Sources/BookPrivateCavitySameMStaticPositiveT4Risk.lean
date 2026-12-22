module

public import BookPrivateCavitySameMStaticPositiveT4Mix
public import BookPrivateCavitySameMStaticPositiveT4Anneal
public import BookSingleSurvivalPrefixCompletion

public import BookPrivateCavitySameMStaticPositiveT4HostRank
public import BookPrivateCavitySameMStaticPositiveT4LocalCavity
public import BookPrivateCavitySameMStaticPositiveT4Clock
public import BookPrivateCavitySameMStaticPositiveT4ActualCut
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation AnnealFixed RankPermutation GlobalRankLaw
open Catalog Eager Replay PriorCompetition PreparedCalibration PathLayout OffPathEnvelope WitnessMass PairScore FirstMoment PrefixCompletion
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def t4Risk {v : ℕ} (F : Finset Edge) (U : Finset ℕ) (labels : Fin v→ℕ)
    (d n B : ℕ) (D : ℝ) (G : Graph) : ℝ :=
  ∑ r : {e // e∈F},∑ s : {e // e∈F},
    (pay F (2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)) G +
      (if F⊆G.toFinset ∧ seedExtra G F U then 1 else 0) +
      t4ShortScore Subtype.val F labels r s d n D G)

theorem t4Risk_zero_of_missing {v : ℕ} (F : Finset Edge) (U : Finset ℕ) (labels : Fin v→ℕ)
    (d n B : ℕ) (D : ℝ) (G : Graph) (hF : ¬F⊆G.toFinset) :
    t4Risk F U labels d n B D G=0 := by
  classical
  have hP : ¬∀ e∈F,e∈G := fun h=>hF (fun e he=>List.mem_toFinset.mpr (h e he))
  have hs (r s : {e // e∈F}) (a b c : Fin d) (code : CodeEvent.Code n v a.1 b.1 c.1) :
      ¬isLive code (fun i=>{(t4IndexPair r s i : {e // e∈F}).val}) F labels G :=
    fun h=>hF (((FixedGate.guard_spec _ _ _ _ h.1).1).trans h.2)
  simp only [t4Risk,t4ShortScore,pay,ite_eq_right hP,hF,false_and,ite_false,hs,Finset.sum_const_zero,add_zero]

set_option maxHeartbeats 1300000 in
theorem t4_host_suffix_sandwich
    (T : Finset Offer) (G : Graph) (F : Finset Edge)
    (hF : F⊆G.toFinset) (hN : 2≤F.card) (hG : G.Nodup)
    {v : ℕ} (U : Finset ℕ) (labels : Fin v→ℕ) (hU : U=Finset.univ.image labels)
    (hCan : ∀ e∈F,e.1<e.2) (hKnown : ∀ e∈F,e.1∈U ∧ e.2∈U)
    (hFree : ∀ t : Offer,¬faceEdges t⊆F)
    (d n B : ℕ) (D ε : ℝ) (hD : 0<D)
    (hVert : ∀ t∈suffixCatalog T G,∀ x∈faceVerts t,x<n)
    (hB : ∀ e : HostEdge G,((physicalCatalog G (suffixCatalog T G).toFinset
      (suffixCatalog_eligible T G)).offers e).card≤B)
    (fuel : ℕ) (hf : Fintype.card (OfferType (suffixCatalog T G))≤fuel+1) (hd : d≤fuel+1)
    (hCal : ∀ X : Layout {e // e∈F} (suffixCatalog T G) fuel,
      (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
      ∀ get : Address {e // e∈F} G (suffixCatalog T G) fuel→ℝ,
      let foc (r : {e // e∈F}) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
      pathConditions get (fuel+1) (rootCall X.r (foc X.r)) 1 (X.stem++X.left) →
      pathConditions get (fuel+1) (rootCall X.s (foc X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X foc D (fuel+1))
    (hPriv :
      let Q := benchmark D 1
      let A := ∏ r : {e // e∈F},
        (callMass (rootCall (L:=fuel) (os:=suffixCatalog T G) r {⟨r.1,hF r.2⟩}) (fuel+1) 1).toReal
      (1-ε)^F.card*Q^F.card≤A ∧ A≤(1+ε)^F.card*Q^F.card) :
    (1-ε)^F.card*(benchmark D 1)^F.card-t4Risk F U labels d n B D G≤t4SuffixProbability T F G ∧
    t4SuffixProbability T F G≤(1+ε)^F.card*(benchmark D 1)^F.card+t4Risk F U labels d n B D G := by
  classical
  let Root := {e // e∈F}
  let os := suffixCatalog T G
  let focus (r : Root) : Finset (HostEdge G) := {⟨r.1,hF r.2⟩}
  let tags : List Root := Finset.univ.toList
  have hFoc (r : Root) : physicalFocus (focus r)={r.1} := by simp [focus,physicalFocus]
  let : Nontrivial Root := Fintype.one_lt_card_iff_nontrivial.mp (by
    change 1<Fintype.card {e // e∈F}
    simpa only [Fintype.card_coe] using Nat.lt_of_succ_le hN)
  have hRank := t4_fixed_host_rank_coupling (L:=fuel) (g:=G) (os:=os)
    (Fintype.equivFin (OfferType os)).symm (fun t ht=>suffixCatalog_eligible T G t (List.mem_toFinset.mpr ht))
      hG focus (fuel+1) hf
  have hClock := t4_pointwise_witness_score (g:=G) (os:=os) (L:=fuel) focus Subtype.val hFoc
    Subtype.val_injective (fuel+1) d n B le_rfl hd 1 hD F U labels hF hCan hKnown hFree
      (fun r=>r.2) hU hVert (suffixCatalog_eligible T G) hB hCal
  have hTest (K : Graph) : t4RootTerminalTest tags focus K = t4SeedHit F K := by
    apply Bool.eq_iff_iff.mpr
    rw [t4RootTerminalTest_spec,t4SeedHit_spec]
    constructor
    · intro h e he
      have hh := h ⟨e,he⟩ (by simp [tags])
      rw [hFoc] at hh
      exact List.mem_toFinset.mpr (hh e (by simp))
    · intro h r _ a ha
      rw [hFoc] at ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact List.mem_toFinset.mp (h r.2)
  change |prob (suffixLaw T G)
        (fun r=>t4RootTerminalTest tags focus (suffixTerminal T G r)) -
       ∏ r : Root,(callMass (rootCall (L:=fuel) (os:=os) r (focus r)) (fuel+1) 1).toReal| ≤ _
    at hRank
  simp only [hTest] at hRank
  change |t4SuffixProbability T F G - ∏ r : Root,
    (callMass (rootCall (L:=fuel) (os:=os) r (focus r)) (fuel+1) 1).toReal| ≤ _ at hRank
  have hW : (∑ r : Root,∑ s : Root,
      (2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)+
        (if seedExtra G F U then 1 else 0)+t4ShortScore Subtype.val F labels r s d n D G)) =
      t4Risk F U labels d n B D G := by
    have hp : ∀ e∈F,e∈G := fun e he=>List.mem_toFinset.mp (hF he)
    simp only [t4Risk,pay,ite_eq_left hp,hF,true_and]
    apply Finset.sum_congr (by ext r; exact ⟨fun _=>Finset.mem_attach _ _,fun _=>Finset.mem_univ _⟩)
    intro r _
    apply Finset.sum_congr (by ext r; exact ⟨fun _=>Finset.mem_attach _ _,fun _=>Finset.mem_univ _⟩)
    intro s _
    rfl
  have hh := abs_le.mp (hRank.trans (hClock.trans_eq hW))
  let A := ∏ r : Root,(callMass (rootCall (L:=fuel) (os:=os) r (focus r)) (fuel+1) 1).toReal
  change _ ≤ A ∧ A ≤ _ at hPriv
  change -t4Risk F U labels d n B D G ≤ t4SuffixProbability T F G-A ∧ _ at hh
  exact ⟨by linarith only [hPriv.1,hh.1],by linarith only [hPriv.2,hh.2]⟩

theorem t4_risk_prefix_bound (T : Finset Offer) (good : ℕ→Graph→Prop)
    (steps : ℕ) (g : Graph) {v : ℕ} (F : Finset Edge) (U : Finset ℕ) (labels : Fin v→ℕ)
    (d n B : ℕ) (D p S : ℝ) (hD : 0<D) (hp : 0≤p) (hS : 0≤S) (hDcal : D=(n:ℝ)*p^2)
    (hSpread : ∀ E : Finset Edge,E.card≤F.card+6*d+1 → guardedSeedSurvival T E good steps 0 g≤S*p^E.card) :
    let qLong := 2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)
    prefixValue T good (t4Risk F U labels d n B D) steps 0 g ≤
    (F.card:ℝ)^2*(qLong*S*p^F.card+S*p^(F.card+1)*
       ((U.card:ℝ)^2+(((16:ℝ)*((v:ℝ)+4))/((3:ℝ)/4)^2)*(scale D)^27)) := by
  classical
  let qLong := 2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d)
  have hQ : 0≤qLong := by
    have hW := AnnealedBudget.timeBudget_nonneg hD
    have hSc := scale_pos hD.le
    unfold qLong coeff
    positivity
  dsimp only
  unfold t4Risk
  rw [prefix_sum]
  have hBnd (r s : {e // e∈F}) := t4_prefix_pair_risk v n d (fun i=>{(t4IndexPair r s i).val})
    F labels U T good steps 0 g D p S qLong hD hp hS hQ hDcal hSpread
  let C := qLong*S*p^F.card+S*p^(F.card+1)*
       ((U.card:ℝ)^2+(((16:ℝ)*((v:ℝ)+4))/((3:ℝ)/4)^2)*(scale D)^27)
  refine le_trans (b := ∑ _r : {e // e∈F}, ∑ _s : {e // e∈F}, C) (Finset.sum_le_sum (fun r _=>?_)) ?_
  · rw [prefix_sum]
    exact Finset.sum_le_sum (fun s _=>hBnd r s)
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    dsimp [C,qLong]
    ring_nf
    rfl

theorem t4_prefix_probability_sandwich (T : Finset Offer) (good : ℕ→Graph→Prop)
    (steps : ℕ) (g : Graph) {v : ℕ} (F : Finset Edge) (U : Finset ℕ) (labels : Fin v→ℕ)
    (d n B : ℕ) (D ε : ℝ)
    (hLocal : ∀ G,good steps G → F⊆G.toFinset →
      (1-ε)^F.card*(benchmark D 1)^F.card-t4Risk F U labels d n B D G≤t4SuffixProbability T F G ∧
      t4SuffixProbability T F G≤(1+ε)^F.card*(benchmark D 1)^F.card+t4Risk F U labels d n B D G) :
    let μ := prob (mixedLaw T steps g) (fun x=>t4SeedHit F (suffixTerminal T (host g x.1) x.2))
    let pres := guardedSeedSurvival T F good steps 0 g
    let R := prefixValue T good (t4Risk F U labels d n B D) steps 0 g
    let ρ := 1-guardedSeedSurvival T ∅ good steps 0 g
    (1-ε)^F.card*(benchmark D 1)^F.card*pres-R ≤ μ ∧
    μ ≤ (1+ε)^F.card*(benchmark D 1)^F.card*pres+R+ρ := by
  classical
  let A := (1-ε)^F.card*(benchmark D 1)^F.card
  let B' := (1+ε)^F.card*(benchmark D 1)^F.card
  let R := t4Risk F U labels d n B D
  have hL (i : ℕ) (G : Graph) (hGood : i=steps ∧ good i G) :
      pay F A G + (-1)* R G ≤ t4SuffixProbability T F G ∧
      t4SuffixProbability T F G ≤ pay F B' G + R G := by
    have hG : good steps G := hGood.1 ▸ hGood.2
    by_cases hF : F⊆G.toFinset
    · have hh : ∀ e∈F,e∈G := fun e he=>List.mem_toFinset.mp (hF he)
      have h := hLocal G hG hF
      rw [pay,ite_eq_left hh,pay,ite_eq_left hh]
      change A-R G≤_ ∧ _≤B'+R G at h
      constructor <;> linarith only [h.1,h.2]
    · have hh : ¬∀ e∈F,e∈G := fun h=>hF (fun e he=>List.mem_toFinset.mpr (h e he))
      have hz : R G=0 := t4Risk_zero_of_missing _ _ _ _ _ _ _ _ hF
      rw [pay,ite_eq_right hh,pay,ite_eq_right hh,hz,t4SuffixProbability_zero_of_missing T F G hF]
      norm_num
  have hM := t4_mix_guard_gap T F good steps 0 g
  have hLo := prefix_mono_good T good
    (fun G=>pay F A G + (-1)*R G) (t4SuffixProbability T F) steps 0 g
    (fun G hG=>(hL steps G ⟨rfl,by simpa using hG⟩).1)
  have hHi := prefix_mono_good T good (t4SuffixProbability T F)
    (fun G=>pay F B' G + R G) steps 0 g
    (fun G hG=>(hL steps G ⟨rfl,by simpa using hG⟩).2)
  rw [prefix_add,prefix_pay,PrefixCompletion.prefix_const_mul] at hLo
  rw [prefix_add,prefix_pay] at hHi
  dsimp [A,B',R] at hLo hHi
  dsimp only at hM ⊢
  exact ⟨by linarith only [hLo,hM.1],by linarith only [hHi,hM.2]⟩

end
end JSP960.BookPrivateCavity.SameM

