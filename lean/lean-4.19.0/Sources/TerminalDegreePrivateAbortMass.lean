module

public import TerminalDegreePrivateScoutGrid
public import TerminalDegreeVisitMass
@[expose] public section

/-! Average the four actual private abort costs over the complete
live neighbor row. All costs are uniform for a frozen history. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope
open CanonicalDefect Chronological SeedOrigin ActualSpines
open scoped ENNReal BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def degreeSingleOldCost (N ell : ℕ) (σ D d : ℝ) :=
  (4+ell:ℝ)^(3*ell)*(N:ℝ)^σ*(d⁻¹+(D^ell)⁻¹)*(scale D)^7

def degreeInternalCost (N ell : ℕ) (σ D : ℝ) :=
  (10+ell:ℝ)^(3*ell+2)*(N:ℝ)^σ*(2*t4CutP N+(D^ell)⁻¹)*(scale D)^15

def degreeAbortCost (N ell J R : ℕ) (σ D d : ℝ) :=
  (R:ℝ)/d+(scale D)^7/(J+1:ℝ)+degreeInternalCost N ell σ D+
    (R:ℝ)*degreeSingleOldCost N ell σ D d

theorem degree_measure_union_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A B : Set Ω) : (μ (A∪B)).toReal≤(μ A).toReal+(μ B).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    (measure_union_le (μ:=μ) A B)
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h

set_option maxHeartbeats 1550000 in
theorem degree_private_abort_seed_mass
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (N K ell M fuel J : ℕ) {σ D : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N)
    (hp1 : t4CutP N≤1) (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^ell*t4CutP N≤1) (hSmall' : D^ell≤(N:ℝ)*t4CutP N) (hK : 10+ell≤K) (hEll : 1<ell)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1) (hJ : J+1≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<N ∧ e.2<N)
    (hRange : ∀ T∈os,∀ x∈faceVerts T,x<N)
    (u : Fin N) (A : Finset (Fin N)) (hDen : (N:ℝ)*t4CutP N/2≤(A.card:ℝ))
    (focus : Fin N→Unit→Finset (HostEdge g))
    (hSeed : ∀ x∈A,u≠x ∧ edge u.val x.val∈g.toFinset ∧
      (physicalCall (rootCall (os:=os) (L:=L) () (focus x ()))).focus={edge u.val x.val})
    (hCal : ∀ x∈A, ∀ X : Layout Unit os L,
      (X.stem++X.left).length≤J+1 → (X.stem++X.right).length≤J+1 →
      ∀ get : Address Unit g os L→ℝ,
      pathConditions get fuel (rootCall X.r (focus x X.r)) 1 (X.stem++X.left) →
      pathConditions get fuel (rootCall X.s (focus x X.s)) 1 (X.stem++X.right) →
      SiteCalibrated X (focus x) D fuel)
    (i : I) (S : Finset ((OfferType os)⊕(I×Address Unit g os L))) (H : Finset ℕ)
    (hDummy : ∀ o,Sum.inr (i,o)∉S)
    (hSeen : ∀ T : OfferType os,Sum.inl T∈S→faceVerts T.val⊆H)
    (hOld : ∀ w∈H,w<N) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    (∑ x∈A,(μ {z | degreeScoutChecked i (rootCall () (focus x ())) fuel J (1:ℝ) S z=none}).toReal)/(A.card:ℝ) ≤
      degreeAbortCost N ell J H.card σ D A.card := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
  let hi := fun T h=>hw T (List.mem_toFinset.mpr h)
  let cr (x : Fin N) := rootCall (os:=os) (L:=L) () (focus x ())
  let D₀ := Address Unit g os L→ℝ
  let U (x : Fin N) : Set D₀ := {z | degreeScoutChecked i (cr x) fuel J (1:ℝ) S z=none}
  let B : Set D₀ := {z | ∀ o,z o∈Icc (0:ℝ) 1}
  let W (x : Fin N) (w : ℕ) := degreeActualOldMarkEvent (cr x) {u.val,x.val} fuel J w
  let Cap (x : Fin N) : Set D₀ := {z | z∈B ∧ J<(canonicalVisits (cr x) fuel 1 z).1.countP degreeEntryBit}
  let Extra (x : Fin N) := degreeActualInternalBad hi (cr x) fuel J u.val x.val
  let Init (x : Fin N) : Set D₀ := if x.val∈H then univ else ∅
  have hd : 0<(A.card:ℝ) := lt_of_lt_of_le (by positivity) hDen
  have hAst : A.Nonempty := card_pos.mp (by exact_mod_cast hd)
  have hBox : ∀ᵐ z ∂μ,z∈B :=
    (degree_unit_private_clocks_ae (Address Unit g os L)).mono (fun z h o=>(h o).1)
  have hU (x) (hx : x∈A) : (μ (U x)).toReal≤
      (if x.val∈H then (1:ℝ) else 0)+(μ (Cap x)).toReal+(μ (Extra x)).toReal+
        ∑ w∈H,(μ (W x w)).toReal := by
    have hae : U x =ᵐ[μ] U x ∩ B := by
      change ∀ᵐ z ∂μ, z ∈ U x ↔ z ∈ U x ∩ B
      filter_upwards [hBox] with z hz
      simp [hz]
    have heq : μ (U x)=μ (U x∩B) := measure_congr hae
    rw [heq]
    have hSub : U x∩B⊆Init x∪Cap x∪Extra x∪(⋃ w : H,W x w.val) := by
      intro z hz
      have hh := degree_private_abort_has_actual_witness hi i (focus x ()) (cr x) rfl fuel J u.val x.val hF
        (fun h=>(hSeed x hx).1 (Fin.ext h)) (hSeed x hx).2.1 (hSeed x hx).2.2 S H hDummy hSeen
        (degreeFillEntryValue (1:ℝ) z) hz.2 hz.1
      rcases hh with h|h|h|⟨w,hw,he⟩
      · exact Or.inl (Or.inl (Or.inl (by simp [Init,h])))
      · exact Or.inl (Or.inl (Or.inr ⟨hz.2,h⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨w,hw⟩,he⟩)
    have hM₀ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hSub)
    have hA := degree_measure_union_real μ (Init x∪Cap x∪Extra x) (⋃ w : H,W x w.val)
    have hB := degree_measure_union_real μ (Init x∪Cap x) (Extra x)
    have hC := degree_measure_union_real μ (Init x) (Cap x)
    have hW := degree_measure_cover_real μ H (⋃ w : H,W x w.val) (W x) (fun _ h=>h)
    have h0 : (μ (Init x)).toReal = if x.val∈H then 1 else 0 := by
      by_cases h : x.val∈H <;> simp [Init,h]
    rw [h0] at hC
    linarith
  have hCap (x) (hx : x∈A) : (μ (Cap x)).toReal≤(scale D)^7/(J+1:ℝ) := by
    apply degree_actual_visit_budget hw () (focus x) fuel J M hF hJ
      (Or.inl ⟨rfl,by simp [(hSeed x hx).2.2]⟩) (by linarith) hM' hM
    intro p hp' hLen z hz
    apply hCal x hx (singleLayout () p hp') (by simpa [singleLayout] using hLen) (by simp [singleLayout])
      z hz
    cases fuel <;> trivial
  have hExtra := degree_actual_internal_bad_budget hw N K ell M fuel J hC hN hp hp1 hD hD1 hSmall hK
    hM hM' hF hg u A hDen focus hSeed (fun x hx X a b=>hCal x hx X (by omega) (by omega))
  have hOldCost (w : ℕ) (hwH : w∈H) :
      (∑ x∈A,(μ (W x w)).toReal)/(A.card:ℝ) ≤ degreeSingleOldCost N ell σ D A.card := by
    let v : Fin N := ⟨w,hOld w hwH⟩
    apply degree_actual_one_old_mark_budget hw N K ell M fuel J hC hN hp hp1 hD hD1 hSmall' (by omega) hEll
      hM hM' hF (by omega) hg hRange u v A hAst focus
      (fun x hx=>⟨(hSeed x hx).1.symm,(hSeed x hx).2⟩)
    intro x hx p hp' hLen z hz
    apply hCal x hx (singleLayout () p hp') (by simp [singleLayout]; omega) (by simp [singleLayout]) z hz
    cases fuel <;> trivial
  have hInit : (∑ x∈A,if x.val∈H then (1:ℝ) else 0)≤H.card := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    have hSub : (A.filter (fun x=>x.val∈H)).image Fin.val⊆H := by
      intro w hw
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hw
      exact (mem_filter.mp hx).2
    have hh := Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hh
    exact_mod_cast hh
  apply (div_le_div_of_nonneg_right (sum_le_sum hU) hd.le).trans
  simp only [sum_add_distrib,add_div]
  have hCapA : (∑ x∈A,(μ (Cap x)).toReal)/(A.card:ℝ)≤(scale D)^7/(J+1:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have h := sum_le_sum hCap
    simpa [nsmul_eq_mul,mul_comm] using h
  have hOldA : (∑ x∈A,∑ w∈H,(μ (W x w)).toReal)/(A.card:ℝ)≤
      (H.card:ℝ)*degreeSingleOldCost N ell σ D A.card := by
    rw [sum_comm,Finset.sum_div]
    simpa [nsmul_eq_mul] using sum_le_sum hOldCost
  have hExtra' : (∑ x∈A,(μ (Extra x)).toReal)/(A.card:ℝ)≤degreeInternalCost N ell σ D := hExtra
  unfold degreeAbortCost
  exact add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right hInit hd.le) hCapA) hExtra') hOldA

#print axioms degree_private_abort_seed_mass
end
end JSP960.TerminalDegreeAdaptive
