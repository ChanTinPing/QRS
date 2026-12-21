module

public import CriticalQuerySupercriticalFiniteProduct
public import CriticalQuerySupercriticalIndependentMasks
public import CriticalQuerySupercriticalFilterBinomialExplicit
public import CriticalQuerySupercriticalPoissonClip
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]

omit [Fintype I] [DecidableEq I] in
theorem native_indicator_marginal (P : FiniteLaw X) (A : X→Prop) :
    let x := eventProb P A
    (mapLaw P (fun w=>decide (A w))).mass= (fun b=>bernWeight x b) := by
  intro x
  funext b
  cases b with
  | false =>
    change (∑ w : X,if decide (A w)=false then P.mass w else 0)=1-eventProb P A
    unfold eventProb
    rw [←P.total,←sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    by_cases h : A w <;> simp [h]
  | true =>
    change (∑ w : X,if decide (A w)=true then P.mass w else 0)=eventProb P A
    unfold eventProb
    apply sum_congr rfl
    intro w _
    by_cases h : A w <;> simp [h]

theorem native_product_indicators_eq_bits (P : FiniteLaw X) (A : X→Prop) :
    let x := eventProb P A
    let h0 : 0≤x := eventProb_nonneg _ _
    let h1 : x≤1 := eventProb_le_one _ _
    mapLaw (piLaw (fun _ : I=>P)) (fun w i=>decide (A (w i)))=bitField (E:=I) x h0 h1 := by
  intro x h0 h1
  apply eqLaw_of_mass
  funext w
  refine (mass_piMap (fun _ : I=>P) (fun _ z=>decide (A z)) w).trans ?_
  change (∏ i,(mapLaw P (fun z=>decide (A z))).mass (w i))=∏ i,bernWeight x (w i)
  simp only [native_indicator_marginal]
  rfl

theorem native_children_indicators_binomial
    (f : J↪I) (P : FiniteLaw X) (A : X→Prop) (d : ℕ) :
    let x := eventProb P A
    eventProb (piLaw (fun _ : I=>P))
      (fun z=>d≤(univ.filter (fun j : J=>A (z (f j)))).card)=
      ∑ j∈(range (Fintype.card J+1)).filter (fun j=>d≤j),forestBinomialMass (Fintype.card J) x j := by
  intro x
  let L := piLaw (fun _ : I=>P)
  let m (z : I→X) (i : I) := decide (A (z i))
  let B (w : I→Bool) := d≤(forestPositiveSites (w ∘ f)).card
  have hm : (fun z : I→X=>d≤(univ.filter (fun j : J=>A (z (f j)))).card)=B∘m := by
    funext z
    unfold B m Function.comp forestPositiveSites
    congr 2
    ext j
    simp
  rw [hm,←reference_event_mapLaw L m B]
  change eventProb (mapLaw L m) B=_
  change eventProb (mapLaw (piLaw (fun _ : I=>P)) (fun z i=>decide (A (z i)))) B=_
  rw [native_product_indicators_eq_bits P A]
  unfold B
  exact (native_bitfield_embedding_marginal f x (eventProb_nonneg _ _) (eventProb_le_one _ _)
    (fun w=>d≤(forestPositiveSites w).card)).trans
    (native_bitfield_count_binomial_tail x (eventProb_nonneg _ _) (eventProb_le_one _ _) d)

def nativeBinomialChildTail (k : ℕ) (x : ℝ) (d : ℕ) : ℝ :=
  1-∑ j∈range d,forestBinomialMass k x j

theorem native_binomial_child_tail_probability (k : ℕ) (x : ℝ) (hx : 0≤x) (h1 : x≤1) (d : ℕ) :
    nativeBinomialChildTail k x d=
      eventProb (bitField (E:=Fin k) x hx h1) (fun z=>d≤(forestPositiveSites z).card) := by
  rw [native_bitfield_count_binomial_tail,Fintype.card_fin]
  have hZero : ∀ j>k,forestBinomialMass k x j=0 := by
    intro j hj
    simp [forestBinomialMass,Nat.choose_eq_zero_of_lt hj]
  have hShort : (∑ j∈range d,forestBinomialMass k x j)=
      ∑ j∈(range (k+1)).filter (fun j=>j<d),forestBinomialMass k x j := by
    by_cases h : d≤k+1
    · have hh : (range (k+1)).filter (fun j=>j<d)=range d := by
        ext j
        simp only [mem_filter,mem_range]
        exact ⟨fun a=>a.2,fun a=>⟨a.trans_le h,a⟩⟩
      rw [hh]
    · have hh : (range (k+1)).filter (fun j=>j<d)=range (k+1) := by
        apply filter_eq_self.mpr
        intro j hj
        exact (mem_range.mp hj).trans_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
      rw [hh]
      exact (sum_subset (range_mono (Nat.le_of_lt (Nat.lt_of_not_ge h)))
        (fun j _ hj=>hZero _ (by rw [mem_range] at hj; omega))).symm
  unfold nativeBinomialChildTail
  rw [hShort]
  have hTot := native_binomial_mass_total k x
  have hSplit := sum_filter_add_sum_filter_not (range (k+1)) (fun j=>j<d) (forestBinomialMass k x)
  have he : ((range (k+1)).filter fun j=>¬j<d)=((range (k+1)).filter fun j=>d≤j) := by
    ext j
    simp [Nat.not_lt]
  rw [he,hTot] at hSplit
  linarith only [hSplit]

theorem native_clipped_poisson_child_tail_approx
    (W : ℕ) (μ x : ℝ) (hμ : 0≤μ) (hx : 0≤x) (hx1 : x≤1) (d : ℕ) :
    |pathMean (forestPlantedCountReference W μ hμ) (fun j=>nativeBinomialChildTail j.val x d)
      -nativePoissonChildTail (μ*x) d|≤μ/(W+2) := by
  rw [forest_planted_exact_poisson_count_reference,pathMean_mapLaw]
  change |pathMean (window μ hμ (W+2)) (fun j=>nativeBinomialChildTail (decodeWindow j) x d)-
    nativePoissonChildTail (μ*x) d|≤μ/(W+2)
  rw [←show (((W+2:ℕ):ℝ))=(W:ℝ)+2 by push_cast; rfl]
  apply native_poisson_window_bounded_loss μ hμ (W+2) (by omega) (fun k=>nativeBinomialChildTail k x d)
  · intro k
    rw [native_binomial_child_tail_probability k x hx hx1 d]
    exact ⟨eventProb_nonneg _ _,eventProb_le_one _ _⟩
  · exact native_poisson_thinning_acceptance μ x d

#print axioms native_children_indicators_binomial
#print axioms native_clipped_poisson_child_tail_approx
end
end JSP960.CriticalQuery.FixedSample

