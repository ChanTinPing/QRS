module

public import TrueFourCycleForwardMixedCalibration
@[expose] public section

/-! Direct calibration on the unsplit original complete pool after
one fixed pivot and the live discrepant marks have been removed. -/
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
theorem eventually_nonincident_masked_forward_pairs_calibrate {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (full os : List Offer)
      (_hFull : ∀ T∈full,Eligible g T)
      (_hIncluded : os.toFinset⊆full.toFinset)
      (_hinit : ∀ T∈os,Eligible g T)
      (m B k : ℕ) (Root : Type) (pivot : Offer) (key : Fin m ↪ OfferType os)
      (caller : Fin m → Call Root g os B),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ t,Eligible g t → t∈full.toFinset) →
      (∀ e∈g.toFinset,e.1 < e.2) →
      (∀ e∈g.toFinset,e.2 < N) →
      (∀ e∈g.toFinset,|((edgeHitChoices full.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      (∀ e : CutEdge g,(incidence (full.toFinset \ (trimOffers os (forwardMixedBan pivot key)).toFinset)
        e.val).card≤7) →
      (8*Real.exp 1*D≤k) → (k=0 ∨ k-1≤B) →
      (∀ i,(caller i,key i)∈catalog (caller i)) →
      (∀ i,(caller i).focus.card=1) →
      ∀ i : Fin m,∀ t∈Icc (0:ℝ) 1,
        callMass (reducedRoot (forwardMixedBan pivot key) (nextCall (caller i,key i))) k t≤
          ENNReal.ofReal ((1+3*x^(-a/4))^2)*weightENN D t := by
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := exists_nat_ge ((7:ℝ)^(4/a))
  have hLarge : ∀ᶠ N : ℕ in atTop, (7:ℝ)≤(N:ℝ)^(a/4) := by
    filter_upwards [eventually_ge_atTop C,hCast (eventually_ge_atTop (0:ℝ))] with N hN hNon
    have hQ : (7:ℝ)^(4/a)≤(N:ℝ) := hC.trans (by exact_mod_cast hN)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hQ (by positivity : 0≤a/4)
    rwa [←Real.rpow_mul (by norm_num : (0:ℝ)≤7),
      show 4/a*(a/4)=1 by field_simp,Real.rpow_one] at hh
  filter_upwards [eventually_sharedIntegerCut_banned_pair ha haε,hLarge] with N hBase hN
  intro g full os hFull hIncluded hinit m B k Root pivot key caller x H m₀ D
  intro hPool hSort hRange hRow hWheel hRows hK hB hCat hOne i t ht
  let ban := forwardMixedBan pivot key
  let sub := trimOffers os ban
  have hw0 : ∀ T∈full.toFinset,Eligible g T := fun T he => hFull T (List.mem_toFinset.mp he)
  have hIncl : sub.toFinset⊆full.toFinset := fun _ he =>
    hIncluded (List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp he)))
  have hwS : ∀ T∈sub.toFinset,Eligible g T := fun T he => hw0 T (hIncl he)
  let c := reducedRoot ban (nextCall (caller i,key i))
  obtain ⟨e,f,hef,hF,he,hf⟩ := forward_reduced_canonical_pair hinit ban
    (caller i) (key i) (hCat i) (hOne i)
  have hJ (u : CutEdge g) : ((incidence (full.toFinset \ sub.toFinset) u.val).card:ℝ)≤7 := by
    exact_mod_cast hRows u
  have hPar : (key i).val∉sub.toFinset := by
    intro hIn
    have hNo := ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hIn)).2
    exact hNo (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hCap : k=0 ∨ c.history.back.length+(k-1)≤B := by simpa [c,reducedRoot,rootCall,History.empty] using hB
  have hQ := (hBase g full sub hw0 hwS hIncl hPool hSort hRange hRow hWheel e
    7 (by norm_num) hN hJ Unit B k hK c e f hef hF rfl hCap (key i).val hPar he hf t ht).2
  have hM : callMass c k t≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    unfold callMass
    exact prob_le_one)
  rw [show callMass c k t=ENNReal.ofReal (callMass c k t).toReal from (ENNReal.ofReal_toReal hM).symm]
  unfold weightENN
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hQ

end
end JSP960.TrueFourCycle
