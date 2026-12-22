module

public import TrueFourCycleCoordinateSplit
@[expose] public section

/-! Cause-specific clock identity for an actual accepted triangle. The
three tested resources use a single disabled physical clock array,
exactly as in the genuine marginal evolution. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem orders_agree (L R : List Offer) (c d : Offer → ℝ)
    (hL : L.Nodup) (hR : R.Nodup) (hmem : ∀ u, u ∈ L ↔ u ∈ R)
    (hc : InjOn c {u | u ∈ L}) (hd : ∀ u ∈ R, d u = c u) (s : ℝ) :
    openedOrder L c s = openedOrder R d s := by
  have hi : InjOn d {u | u ∈ R} := by
    intro x hx y hy he
    change x ∈ R at hx
    change y ∈ R at hy
    exact hc ((hmem _).mpr hx) ((hmem _).mpr hy) (by simpa only [hd x hx, hd y hy] using he)
  have hP : (openedOrder L c s).Perm (openedOrder R d s) := by
    apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hL c s)
      (openedOrder_nodup hR d s)).mpr
    intro u
    rw [mem_openedOrder,mem_openedOrder,hmem]
    exact ⟨fun ⟨h,h'⟩ => ⟨h, (hd _ h).symm ▸ h'⟩,
      fun ⟨h,h'⟩ => ⟨h, hd _ h ▸ h'⟩⟩
  let r (u v : Offer) : Prop := c u < c v ∨ u = v
  let : Std.Antisymm r := ⟨by
    intro u v huv hvu
    rcases huv with h | h
    · rcases hvu with h' | h'
      · exact (lt_asymm h h').elim
      · exact h'.symm
    · exact h⟩
  refine List.Perm.eq_of_pairwise' (r:=r) ?_ ?_ hP
  · exact (openedOrder_sorted hL c hc s).imp Or.inl
  · apply (openedOrder_sorted hR d hi s).imp_of_mem
    intro u v hu hv h
    have hu' : u ∈ R := (mem_openedOrder _ _ _ _).mp hu |>.1
    have hv' : v ∈ R := (mem_openedOrder _ _ _ _).mp hv |>.1
    exact Or.inl (by simpa only [hd u hu',hd v hv'] using h)

private theorem before_eq_cutoff (L : List Offer) (c : Offer → ℝ)
    (hL : L.Nodup) (hc : InjOn c {u | u ∈ L})
    {s t : ℝ} (ht : s ≤ t) (hs : ∀ u ∈ L, c u ≠ s) :
    beforeClock c (openedOrder L c t) s = openedOrder L c s := by
  rw [openedOrder_prefix hL c hc ht,beforeClock,List.filter_append]
  have hA : ∀ u ∈ openedOrder L c s, decide (c u < s) = true := by
    intro u hu
    have h := (mem_openedOrder L c s u).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hs u h.1))
  have hB : ∀ u ∈ (openedOrder L c t).filter (fun u => decide (s < c u)),
      decide (c u < s) = false := by
    intro u hu
    exact decide_eq_false (not_lt_of_gt (of_decide_eq_true (List.mem_filter.mp hu).2))
  have h1 : (openedOrder L c s).filter (fun u => decide (c u < s)) =
      openedOrder L c s := List.filter_eq_self.mpr hA
  have h2 : ((openedOrder L c t).filter (fun u => decide (s < c u))).filter
      (fun u => decide (c u < s)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by simp [hB u hu])
  simp [h1,h2]

def rawAcceptance (S : Finset Offer) (g : Graph) (T : Offer) (t : ℝ)
    (x : S → ℝ) : ℝ :=
  pind (T ∈ (scan g (openedOrder S.toList (rosterClock S x) t)).2)

def rawGateEligibility (S : Finset Offer) (g : Graph) (T : Offer) (s : ℝ)
    (x : S → ℝ) : ℝ :=
  pind (Eligible (scan g (openedOrder S.toList (rosterClock S x) s)).1 T)

theorem measurable_rawAcceptance (S : Finset Offer) (g : Graph) (T : Offer) (t : ℝ) :
    Measurable (rawAcceptance S g T t) :=
  measurable_scan_two_lists S.toList (rosterClock S) (fun _ => t) (fun _ => t)
    (measurable_rosterClock S) measurable_const measurable_const
    (fun L _ => pind (T ∈ (scan g L).2))

theorem measurable_rawGateEligibility (S : Finset Offer) (g : Graph) (T : Offer) :
    Measurable (fun z : (S → ℝ) × ℝ => rawGateEligibility S g T z.2 z.1) :=
  measurable_scan_two_lists S.toList (fun z : (S → ℝ) × ℝ => rosterClock S z.1)
    (fun z => z.2) (fun z => z.2)
    (fun u => (measurable_rosterClock S u).comp measurable_fst) measurable_snd measurable_snd
    (fun L _ => pind (Eligible (scan g L).1 T))

theorem rawAcceptance_eq_split (S : Finset Offer) (g : Graph) (T : Offer)
    (hT : T ∈ S) (t : ℝ) (x : S → ℝ) (hx : Function.Injective x) :
    rawAcceptance S g T t x =
      (Iic t).indicator (fun s => rawGateEligibility (S.erase T) g T s
        (splitGateCoordinate S T hT x).1) (splitGateCoordinate S T hT x).2 := by
  let S' := S.erase T
  let z := splitGateCoordinate S T hT x
  let c := rosterClock S' z.1
  let C := rosterClock S x
  let s := z.2
  have hm (u : Offer) : u ∈ S.toList ↔ u ∈ T :: S'.toList := by
    simp only [Finset.mem_toList,List.mem_cons,S',Finset.mem_erase]
    exact ⟨fun h => if hu : u = T then Or.inl hu else Or.inr ⟨hu,h⟩,fun h =>
      h.elim (fun hu => hu.symm ▸ hT) And.right⟩
  have hi (A : Finset Offer) (y : A → ℝ) (hy : Function.Injective y) :
      InjOn (rosterClock A y) {u | u ∈ A.toList} := by
    intro u hu v hv hE
    have hu' : u ∈ A := Finset.mem_toList.mp hu
    have hv' : v ∈ A := Finset.mem_toList.mp hv
    exact congrArg Subtype.val (hy (by simpa only [rosterClock,dite_eq_left hu',dite_eq_left hv'] using hE))
  have hOrd : T ∉ S'.toList := by simp [S']
  have hEq := orders_agree S.toList (T :: S'.toList) C (gateClock c T s)
    (Finset.nodup_toList _) (List.nodup_cons.mpr ⟨hOrd,Finset.nodup_toList _⟩)
    hm (hi S x hx) (fun u hu => gateClock_split_eq S T hT x u (Finset.mem_toList.mp ((hm u).mpr hu))) t
  have hx' : Function.Injective z.1 := by
    rw [show z = splitGateCoordinate S T hT x from rfl, splitGateCoordinate_apply]
    intro u v hh
    exact Subtype.ext (congrArg (fun w : S => w.val) (hx hh))
  have hn : ∀ u ∈ S'.toList, c u ≠ s := by
    intro u hu
    have hu' : u ∈ S' := Finset.mem_toList.mp hu
    have h := Finset.mem_erase.mp hu'
    have he : c u = x ⟨u,h.2⟩ := by
      unfold c
      rw [show z = splitGateCoordinate S T hT x from rfl,splitGateCoordinate_apply]
      simp [rosterClock,hu']
    have hs : s = x ⟨T,hT⟩ := congrArg Prod.snd (splitGateCoordinate_apply S T hT x)
    rw [he,hs]
    exact fun he => h.1 (congrArg Subtype.val (hx he))
  have hAcc := raw_gate_acceptance S'.toList c T g (Finset.nodup_toList _)
    hOrd (hi S' z.1 hx') s t hn
  rw [← hEq] at hAcc
  change pind (T ∈ (scan g (openedOrder S.toList C t)).2) =
    (Iic t).indicator (fun a => rawGateEligibility S' g T a z.1) s
  by_cases hs : s ≤ t
  · rw [Set.indicator_of_mem (show s ∈ Iic t from hs)]
    rw [before_eq_cutoff S'.toList c (Finset.nodup_toList _) (hi S' z.1 hx') hs hn] at hAcc
    simp only [hs,true_and] at hAcc
    change pind (_) = pind (Eligible (scan g (openedOrder S'.toList c s)).1 T)
    congr 1
    exact propext hAcc
  · rw [Set.indicator_of_notMem (show s ∉ Iic t from hs)]
    simp only [hs,false_and,iff_false] at hAcc
    simp [pind,hAcc]

local notation "U₁" => BookPrivateCavity.clockMeasure

/-- The probability a physical triangle is accepted by time t is the
time integral of the same triangle's three-resource eligibility in the
disabled physical process (one common clock array, not three cavities). -/
theorem uniform_gate_acceptance_integral (S : Finset Offer) (g : Graph) (T : Offer)
    (hT : T ∈ S) {t : ℝ} (ht : t ≤ 1) :
    (∫ x, rawAcceptance S g T t x ∂(PriorityClockLaw.clockMeasure U₁)) =
      ∫ s in Ioc 0 t, ∫ x, rawGateEligibility (S.erase T) g T s x
        ∂(PriorityClockLaw.clockMeasure U₁) := by
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
  let η : Measure (↥(S.erase T) → ℝ) := PriorityClockLaw.clockMeasure U₁
  let f (z : (↥(S.erase T) → ℝ) × ℝ) := rawGateEligibility (S.erase T) g T z.2 z.1
  let ν := volume.restrict (Ioc (0:ℝ) t)
  let : NullSingletonClass U₁ := by unfold BookPrivateCavity.clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let : IsProbabilityMeasure η := by unfold η PriorityClockLaw.clockMeasure; infer_instance
  let : IsFiniteMeasure ν := by
    unfold ν
    exact isFiniteMeasure_restrict.mpr (by simp)
  have hSplit := measurePreserving_splitGateCoordinate U₁ S T hT
  let c (z : (↥(S.erase T) → ℝ) × ℝ) :=
    (Iic t).indicator (fun s => rawGateEligibility (S.erase T) g T s z.1) z.2
  have hc : Integrable f (η.prod ν) :=
    integrable_scan_bit _ (measurable_rawGateEligibility (S.erase T) g T)
  have h0 : (∫ x, rawAcceptance S g T t x ∂μ) =
      ∫ z, c z ∂(η.prod U₁) := by
    rw [← hSplit.integral_comp (splitGateCoordinate S T hT).measurableEmbedding c]
    apply integral_congr_ae
    filter_upwards [PriorityClockLaw.ae_injective (I:=S) U₁] with x hx
    exact rawAcceptance_eq_split S g T hT t x hx
  have hChar : c = (Prod.snd ⁻¹' Iic t).indicator f := by
    funext z
    by_cases hz : z.2 ∈ Iic t
    · simp [f,c,hz,Set.indicator_of_mem]
    · simp [f,c,hz,Set.indicator_of_notMem]
  have hRest : (BookPrivateCavity.clockMeasure.restrict (Iic t)) = ν := by
    unfold BookPrivateCavity.clockMeasure ν
    rw [Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun ⟨h₁,h₂,_⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁,h₂.trans ht⟩⟩
  rw [h0,hChar,integral_indicator (measurable_snd measurableSet_Iic)]
  rw [← Set.univ_prod,← Measure.prod_restrict,Measure.restrict_univ,hRest]
  exact integral_prod_symm f hc

end
end JSP960.TrueFourCycle
