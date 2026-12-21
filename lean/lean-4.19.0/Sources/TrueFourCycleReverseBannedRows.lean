module

public import TrueFourCycleConePerEdgeBans
public import BookPrivateCavityIntegerBanned
@[expose] public section

/-! Uniform per-row cost of the four actual forbidden families at a
preplanted link seam. The original seed is small, the declared long
core costs two, and later relative repair births are controlled in the
relative birth log, not counted by their number. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem c4_incidence_union (F M : Finset Offer) (e : Edge) :
    incidence (F ∪ M) e=incidence F e ∪ incidence M e := by
  classical
  ext T
  simp only [incidence,Finset.mem_filter,Finset.mem_union]
  tauto

def effectiveMixedPathBan {m : ℕ} (R : BirthLog m) (original : Finset Edge)
    (offers core exception : Finset Offer) (ty : Fin m → Offer) : Finset Offer :=
  disabledList original offers ∪ core ∪ R.retainedBirthTypes (R.repairMarks offers) ty ∪ exception

theorem effective_mixed_path_ban_rows
    {L m : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (original : Finset Edge) (hOrg : conePathSeed v xs ⊆ original)
    (R : BirthLog m) (offers core exception : Finset Offer) (ty : Fin m → Offer)
    (hTy : ∀ i,faceVerts (ty i)=R.birthVertices i)
    (a : ℕ) (hSparse : ∀ U,(within U R.seed).card≤a*U.card)
    (hCore : ∀ T ∈ core, faceEdges T ⊆ conePathCore v xs ∧ enabled original T=true)
    (e : Edge) (he : e.1≠e.2) :
    (incidence (effectiveMixedPathBan R original offers core exception ty) e).card ≤
       original.card^2 + 4 + (4*a+24)*R.extra.card + exception.card := by
  have hD := disabled_incidence_le original offers e
  have hC := cone_path_native_bans_per_edge v xs hv hL original hOrg (incidence core e) e he
    (fun T ht => ⟨(Finset.mem_filter.mp ht).2,hCore T (Finset.mem_filter.mp ht).1⟩)
  have hR := R.repair_banned_incidence_le offers ty hTy a hSparse e
  have hM : (incidence exception e).card≤exception.card := Finset.card_filter_le _ _
  unfold effectiveMixedPathBan
  simp only [c4_incidence_union]
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_union_le (incidence (disabledList original offers) e) (incidence core e)
  have h₂ := Finset.card_union_le (incidence (disabledList original offers) e ∪ incidence core e)
    (incidence (R.retainedBirthTypes (R.repairMarks offers) ty) e)
  omega

theorem trimmed_effective_mixed_path_ban_rows
    {L m : ℕ} (v : ℕ) (xs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (original : Finset Edge) (hOrg : conePathSeed v xs ⊆ original)
    (R : BirthLog m) (os : List Offer) (core exception : Finset Offer) (ty : Fin m → Offer)
    (hTy : ∀ i,faceVerts (ty i)=R.birthVertices i)
    (a : ℕ) (hSparse : ∀ U,(within U R.seed).card≤a*U.card)
    (hCore : ∀ T ∈ core, faceEdges T ⊆ conePathCore v xs ∧ enabled original T=true)
    (e : Edge) (he : e.1≠e.2) :
    let ban := effectiveMixedPathBan R original os.toFinset core exception ty
    (incidence (os.toFinset \ (trimOffers os ban).toFinset) e).card ≤
       original.card^2 + 4 + (4*a+24)*R.extra.card + exception.card := by
  classical
  intro ban
  have hSub : incidence (os.toFinset \ (trimOffers os ban).toFinset) e ⊆ incidence ban e := by
    intro T ht
    obtain ⟨hT,heT⟩ := Finset.mem_filter.mp ht
    obtain ⟨hOld,hNew⟩ := Finset.mem_sdiff.mp hT
    have hb : T∈ban := by
      by_contra hn
      exact hNew (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).2 ⟨List.mem_toFinset.mp hOld,hn⟩))
    exact Finset.mem_filter.mpr ⟨hb,heT⟩
  exact (Finset.card_le_card hSub).trans (effective_mixed_path_ban_rows v xs hv hL original hOrg R
    os.toFinset core exception ty hTy a hSparse hCore e he)

open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped ENNReal

theorem calibrated_effective_singleton_pair_le
    {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {B k : ℕ}
    (c d : Call Root g os B) {D t A : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hc : (callMass c k t).toReal ≤ A*benchmark D t)
    (hd : (callMass d k t).toReal ≤ A*benchmark D t) :
    callMass c k t*callMass d k t ≤ ENNReal.ofReal (A^2)*weightENN D t := by
  have hcf : callMass c k t ≠ ⊤ := by unfold callMass; exact measure_ne_top _ _
  have hdf : callMass d k t ≠ ⊤ := by unfold callMass; exact measure_ne_top _ _
  have hm : (callMass c k t).toReal*(callMass d k t).toReal≤A^2*weight D t := by
    have hp := mul_le_mul hc hd ENNReal.toReal_nonneg
      (mul_nonneg hA (by unfold benchmark; positivity))
    calc
      _ ≤ _ := hp
      _ = A^2*(benchmark D t)^2 := by ring
      _ = _ := by rw [benchmark_sq hD ht]; rfl
  have h := ENNReal.ofReal_le_ofReal hm
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hcf,
    ENNReal.ofReal_toReal hdf,ENNReal.ofReal_mul (sq_nonneg A)] at h

theorem eventually_actual_preplanted_path_two_lane_envelope {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ T ∈ os.toFinset, Eligible g T),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ T, Eligible g T → T ∈ os.toFinset) →
      (∀ e ∈ g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e ∈ g.toFinset, |((edgeHitChoices os.toFinset e).card:ℝ)-D| ≤ x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ (L m v : ℕ) (xs : Fin (L+1) ↪ ℕ) (_hv : ∀ i,v≠xs i) (_hL : 3≤L)
      (original : Finset Edge) (_hOrg : conePathSeed v xs ⊆ original)
      (R : BirthLog m) (core exception : Finset Offer) (ty : Fin m → Offer)
      (_hTy : ∀ i,faceVerts (ty i)=R.birthVertices i)
      (sparse : ℕ) (_hSparse : ∀ U,(within U R.seed).card≤sparse*U.card)
      (_hCore : ∀ T ∈ core, faceEdges T ⊆ conePathCore v xs ∧ enabled original T=true),
      let ban := effectiveMixedPathBan R original os.toFinset core exception ty
      let sub := trimOffers os ban
      let J : ℝ := (original.card^2 + 4 + (4*sparse+24)*R.extra.card+exception.card : ℕ)
      J≤x^(a/4) →
      ∀ (B k : ℕ), 8*Real.exp 1*D≤k → k-1≤B →
      ∀ (e f : CutEdge g) (t : ℝ), t ∈ Icc 0 1 →
        callMass (rootCall (g:=g) (os:=sub) (L:=B) () {e}) k t *
        callMass (rootCall (g:=g) (os:=sub) (L:=B) () {f}) k t ≤
          ENNReal.ofReal ((1+3*x^(-a/4))^2)*weightENN D t := by
  filter_upwards [eventually_sharedIntegerCut_banned_singleton ha haε] with N hN
  intro g os hw x H m₀ D hPool hCanon hNBound hRow hWheel L m v xs hv hL
    original hOrg R core exception ty hTy sparse hSparse hCore ban sub J hJ B k hDepth hDepthCap e f t ht
  have hSub : sub.toFinset ⊆ os.toFinset := fun T hT => List.mem_toFinset.mpr
    ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1
  have hwS : ∀ T ∈ sub.toFinset, Eligible g T := fun T hT => hw T (hSub hT)
  have hBound (z : CutEdge g) : ((incidence (os.toFinset \ sub.toFinset) z.val).card:ℝ)≤J := by
    change ((incidence (os.toFinset \ sub.toFinset) z.val).card:ℝ)≤(_:ℕ)
    exact_mod_cast trimmed_effective_mixed_path_ban_rows v xs hv hL original hOrg
      R os core exception ty hTy sparse hSparse hCore z.val (hCanon z.val z.property).ne
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  let A := 1+3*x^(-a/4)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc (z : CutEdge g) : (callMass
      (rootCall (g:=g) (os:=sub) (L:=B) () {z}) k t).toReal ≤ A*benchmark D t := by
    let c : Call Unit g sub B := rootCall () {z}
    have hCap : c.history.back.length+(k-1) ≤ B := by
      simpa [c,rootCall,History.empty] using hDepthCap
    exact (hN g os sub hw hwS hSub hPool hCanon hNBound hRow hWheel z J hJ0 hJ
      hBound Unit B k hDepth c z rfl rfl (Or.inr hCap) t ht).2
  have hD : 0≤D := by dsimp [D,wheelCutDensity]; positivity
  exact calibrated_effective_singleton_pair_le _ _ hD ht.1 hA (hc e) (hc f)


end
end JSP960.TrueFourCycle

