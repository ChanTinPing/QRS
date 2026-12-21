module

public import BookSingleSurvivalUniformCalibration
@[expose] public section
/-! Only realized candidate paths need a cavity certificate. -/
namespace JSP960.BookSingleSurvival.LiveLong
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open Catalog Visits Eager Replay PriorCompetition SeedAndAncestors RareCover
open PathLayout LayoutDegrees PreparedWitness PreparedCalibration
open BlockAssembly ConcreteBlocks FirstKeep ContinuousConditioning WitnessTilt FixedCodeMass
open OffPathTiming OffPathEnvelope WitnessMass AnnealedBudget LongBin
open scoped List ENNReal BigOperators

universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
variable [Fintype Root] [DecidableEq Root]
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

theorem deep_live_event_mass
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (r : Root) (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (d : ℕ) (hd : d ≤ L+1)
    (hR : Regular (physicalCall (rootCall (L:=L) (os:=os) r (focus r))))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ (p : List (OfferType os)) (hp : p ∈ routes (rootCall (L:=L) r (focus r)) d),
      (∃ get : Address Root g os L → ℝ, pathConditions get fuel (rootCall r (focus r)) t p) →
      SiteCalibrated (singleLayout r p ((route_length _ _ _ hp).trans_le hd)) focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      (deepEvent r focus fuel t d) ≤
      ((2*B)^d : ℕ) * (timingBound D (localK D d) 0 d 0 /
        (ENNReal.ofReal ((3:ℝ)/4))^2) := by
  classical
  let P₀ := routes (rootCall (L:=L) (os:=os) r (focus r)) d
  let P := P₀.filter (fun p => ∃ get : Address Root g os L → ℝ,
    pathConditions get fuel (rootCall r (focus r)) t p)
  have hP₀ (p : {p // p ∈ P}) : p.1 ∈ P₀ := (Finset.mem_filter.mp p.2).1
  let K := blockKeep (os:=os) (L:=L) tags focus (fuel-1) cutoff
  let ν := afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) K
  let X (p : {p // p ∈ P}) : Layout Root os L :=
    singleLayout r p.1 ((route_length _ _ _ (hP₀ p)).trans_le hd)
  let E (p : {p // p ∈ P}) : Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) :=
    (Shape.conditioningWitness (prepared (X p) focus fuel hCap)).event
  let F := timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2
  have hF (p : {p // p ∈ P}) : ν (E p) ≤ F := by
    have hcal := hCal p.1 (hP₀ p) (Finset.mem_filter.mp p.2).2
    have hLegal := single_layout_legal r focus d p.1 ((route_length _ _ _ (hP₀ p)).trans_le hd) (hP₀ p)
    have he := positive_prepared_code_mass (X p) focus tags fuel hCap cutoff hD hLegal hcal hKeep
    have hL := route_length (rootCall (L:=L) r (focus r)) d p.1 (hP₀ p)
    change ν (E p) ≤ F
    simpa [X,singleLayout,Layout.lenStem,Layout.lenLeft,Layout.lenRight,hL,F,ν,E,K] using he
  have hCover : deepEvent (L:=L) r focus fuel t d ⊆ ⋃ p, E p := by
    intro x hx
    obtain ⟨hUnit,o,hEntry,hDeep⟩ := hx
    obtain ⟨p,hLen,hCond⟩ := actual_long_path_of_deep_entry r (focus r) fuel hCap t
      (flatten firstBlock x) d o hEntry hDeep
    have hp : p ∈ P := by
      have h := actual_route _ _ _ _ _ hCond
      rw [hLen] at h
      exact Finset.mem_filter.mpr ⟨h,flatten firstBlock x,hCond⟩
    let p' : {p // p ∈ P} := ⟨p,hp⟩
    refine Set.mem_iUnion.mpr ⟨p',?_⟩
    change x ∈ (Shape.conditioningWitness (prepared (X p') focus fuel hCap)).event
    rw [Shape.witness_eq]
    change flatten firstBlock x ∈ Shape.needs (prepared (X p') focus fuel hCap)
    apply paths_imply_prepared_needs (X p') focus fuel hCap _ t t hCond
    · change pathConditions _ fuel (rootCall (L:=L) r (focus r)) t []
      cases fuel <;> trivial
    · exact fun _ => hUnit _
  change ν (deepEvent (L:=L) r focus fuel t d) ≤ ((2*B)^d : ℕ)*F
  calc
    _ ≤ ν (⋃ p, E p) := measure_mono hCover
    _ ≤ ∑' p, ν (E p) := measure_iUnion_le E
    _ = ∑ p : {p // p ∈ P}, ν (E p) := tsum_fintype _
    _ ≤ ∑ _ : {p // p ∈ P}, F := Finset.sum_le_sum (fun p _ => hF p)
    _ = (P.card:ℝ≥0∞)*F := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left
      (by exact_mod_cast (show P.card ≤ (2*B)^d from
        (Finset.card_filter_le _ _).trans (route_count hw _ hR B hB d))) F

theorem deep_live_unrestricted_mass_real
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (r : Root) (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (d : ℕ) (hd : d ≤ L+1)
    (hR : Regular (physicalCall (rootCall (L:=L) (os:=os) r (focus r))))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ (p : List (OfferType os)) (hp : p ∈ routes (rootCall (L:=L) r (focus r)) d),
      (∃ get : Address Root g os L → ℝ, pathConditions get fuel (rootCall r (focus r)) t p) →
      SiteCalibrated (singleLayout r p ((route_length _ _ _ hp).trans_le hd)) focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    (afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff) (deepUnrestricted r focus fuel t d)).toReal ≤
        ((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d := by
  have hNZ : ENNReal.ofReal ((3:ℝ)/4)^2 ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hF (i : ℕ) : (i.factorial:ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast Nat.factorial_ne_zero i
  have hTop : timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2 ≠ ⊤ := by
    unfold timingBound localK
    rw [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hNZ)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hF 0) (hF d)) (hF 0)))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hTop)
    (deep_live_event_mass hw r tags focus fuel hCap t cutoff hD d hd hR B hB hCal hKeep)
  rw [deep_filter_eq]
  refine h.trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have hh := timing_toReal hD 0 d 0
  simp only [Nat.zero_add,Nat.add_zero] at hh
  rw [hh]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,coeff]
  rw [show 4*(B:ℝ)*timeBudget D = (2*(B:ℝ))*(2*timeBudget D) by ring,mul_pow]
  ring_nf
  rw [pow_mul]
  norm_num
  exact Or.inl (by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num)


end
end JSP960.BookSingleSurvival.LiveLong

