module

public import TrueFourCycleForwardRows
public import TrueFourCycleForwardNamedPayment
public import BookPrivateCavityIntegerBanned
@[expose] public section

/-! Calibrate the clean forward pair reruns at the actual common
integer cut. A preliminary fixed pivot deletion can spend one further
entry per row; the genuinely active part itself spends only two. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_reduced_canonical_pair
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (c : Call Root g os B) (T : OfferType os)
    (hCat : (c,T)∈catalog c)
    (hOne : c.focus.card=1) :
    let d := reducedRoot ban (nextCall (c,T))
    ∃ e f : CutEdge g,e≠f ∧ d.focus={e,f} ∧
      e.val∈faceEdges T.val ∧ f.val∈faceEdges T.val := by
  intro d
  let P := actualPresentation Root g os B hinit
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hOne
  have hF : (physicalCall c).focus={a.val} := by simp [physicalCall,physicalFocus,ha]
  have hC := P.childFocus c (c,T) hCat
  change physicalFocus (nextCall (c,T)).focus=faceEdges T.val\(physicalCall c).focus at hC
  have hIn : a.val∈faceEdges T.val := by
    obtain ⟨e,he,heT⟩ := (P.sound c (c,T) hCat).2.2
    change e∈(physicalCall c).focus at he
    rw [hF] at he
    obtain rfl := Finset.mem_singleton.mp he
    exact mem_faceEdges.mpr heT
  have hCard : d.focus.card=2 := by
    change (nextCall (c,T)).focus.card=2
    rw [←Finset.card_map (f:=⟨Subtype.val,Subtype.val_injective⟩)
      (s:=(nextCall (c,T)).focus)]
    change (physicalFocus (nextCall (c,T)).focus).card=2
    rw [hC,hF,Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hIn),
      faceEdges_card,Finset.card_singleton]
  obtain ⟨e,f,hne,hPair⟩ := Finset.card_eq_two.mp hCard
  have hLive (r : CutEdge g) (hr : r∈d.focus) : r.val∈faceEdges T.val := by
    have h : r.val∈physicalFocus (nextCall (c,T)).focus :=
      Finset.mem_map.mpr ⟨r,hr,rfl⟩
    rw [hC] at h
    exact (Finset.mem_sdiff.mp h).1
  exact ⟨e,f,hne,hPair,hLive e (hPair.symm ▸ Finset.mem_insert_self _ _),
    hLive f (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem forward_trimmed_incidence_with_pregate
    {m : ℕ} {os origin : List Offer} (key : Fin m ↪ OfferType os)
    (hSub : os.toFinset⊆origin.toFinset)
    (e : Edge) (J₀ : ℕ)
    (hFirst : (incidence (origin.toFinset \ os.toFinset) e).card≤J₀)
    (hLast : (incidence (os.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset) e).card≤2) :
    (incidence (origin.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset) e).card≤J₀+2 := by
  classical
  have hp : origin.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset =
      (origin.toFinset \ os.toFinset) ∪
        (os.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset) := by
    ext T
    rw [Finset.mem_sdiff,Finset.mem_union,Finset.mem_sdiff,Finset.mem_sdiff]
    constructor
    · rintro ⟨hO,hF⟩
      by_cases hm : T∈os.toFinset
      · exact Or.inr ⟨hm,hF⟩
      · exact Or.inl ⟨hO,hm⟩
    · rintro (⟨hO,hN⟩|⟨hO,hN⟩)
      · refine ⟨hO,fun hF => hN (List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hF)))⟩
      · exact ⟨hSub hO,hN⟩
  rw [hp]
  unfold incidence
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hFirst hLast)

theorem eventually_forward_named_pairs_calibrate {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (origin os : List Offer)
      (_hinit : ∀ T∈os,Eligible g T)
      (_hw0 : ∀ T∈origin.toFinset,Eligible g T)
      (m B k : ℕ) (Root : Type) (key : Fin m ↪ OfferType os)
      (caller : Fin m → Call Root g os B),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      os.toFinset⊆origin.toFinset →
      (∀ t,Eligible g t → t∈origin.toFinset) →
      (∀ e∈g.toFinset,e.1 < e.2) →
      (∀ e∈g.toFinset,e.2 < N) →
      (∀ e∈g.toFinset,|((edgeHitChoices origin.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      (∀ e : CutEdge g,(incidence (origin.toFinset \ os.toFinset) e.val).card≤1) →
      (∀ e : CutEdge g,(incidence (os.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset)
        e.val).card≤2) →
      (8*Real.exp 1*D≤k) → (k=0 ∨ k-1≤B) →
      (∀ i,(caller i,key i)∈catalog (caller i)) →
      (∀ i,(caller i).focus.card=1) →
      ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
        callMass (reducedRoot (forwardNamedBan key) (nextCall (caller i,key i))) k t≤
          ENNReal.ofReal ((1+3*x^(-a/4))^2)*weightENN D t := by
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := exists_nat_ge ((3:ℝ)^(4/a))
  have hLarge : ∀ᶠ N : ℕ in atTop, (3:ℝ)≤(N:ℝ)^(a/4) := by
    filter_upwards [eventually_ge_atTop C,hCast (eventually_ge_atTop (0:ℝ))] with N hN hNon
    have hQ : (3:ℝ)^(4/a)≤(N:ℝ) := hC.trans (by exact_mod_cast hN)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hQ (by positivity : 0≤a/4)
    rwa [←Real.rpow_mul (by norm_num : (0:ℝ)≤3),
      show 4/a*(a/4)=1 by field_simp,Real.rpow_one] at hh
  filter_upwards [eventually_sharedIntegerCut_banned_pair ha haε,hLarge] with N hBase hN
  intro g origin os hinit hw0 m B k Root key caller x H m₀ D hSub hPool hSort hRange hRow
    hWheel hBefore hRows hK hB hCat hOne i t ht
  let sub := trimOffers os (forwardNamedBan key)
  have hIncl : sub.toFinset⊆origin.toFinset := fun T he =>
    hSub (List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp he)))
  have hwS : ∀ T∈sub.toFinset,Eligible g T :=
    fun T he => hinit T (List.mem_of_mem_filter (List.mem_toFinset.mp he))
  let c := reducedRoot (forwardNamedBan key) (nextCall (caller i,key i))
  obtain ⟨e,f,hef,hF,he,hf⟩ := forward_reduced_canonical_pair hinit (forwardNamedBan key)
    (caller i) (key i) (hCat i) (hOne i)
  have hJ (u : CutEdge g) : ((incidence (origin.toFinset \ sub.toFinset) u.val).card:ℝ)≤3 := by
    exact_mod_cast forward_trimmed_incidence_with_pregate key hSub u.val 1 (hBefore u) (hRows u)
  have hPar : (key i).val∉sub.toFinset := by
    intro hIn
    have hNo := (List.mem_filter.mp (List.mem_toFinset.mp hIn)).2
    have hBan : (key i).val∈forwardNamedBan key := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simp [hBan] at hNo
  have hCap : k=0 ∨ c.history.back.length+(k-1)≤B := by simpa [c,reducedRoot,rootCall,History.empty] using hB
  have hQ := (hBase g origin sub hw0 hwS hIncl hPool hSort hRange hRow hWheel e
    3 (by norm_num) hN hJ Unit B k hK c e f hef hF rfl hCap (key i).val hPar he hf t ht).2
  have hM : callMass c k t≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    unfold callMass
    exact prob_le_one)
  rw [show callMass c k t=ENNReal.ofReal (callMass c k t).toReal from (ENNReal.ofReal_toReal hM).symm]
  unfold weightENN
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hQ

end
end JSP960.TrueFourCycle
