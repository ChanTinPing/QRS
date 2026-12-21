module

public import SATEnergyNativeTaxes
@[expose] public section

/-! Support version of exact revelation. To propagate recoverability
through a star, one may use only the positive-support event of the
incoming posteriors, without choosing any measurable argmax. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Reveal
open EnergyBridge
variable {d : ℕ} {Γ : SignedReports d} {s : Bool}

abbrev L (d : ℕ) := SignedLiteralEdgeReport d
abbrev Q (d : ℕ) := CompactPosterior (L d)
abbrev gives (a : L d) (q : Q d) : Prop := compactPosteriorCoeff a q ≠ 0

theorem gives_meas (a : L d) : MeasurableSet {q | gives a q} :=
  ((compactPosteriorCoeff a).continuous.measurable (measurableSet_singleton 0)).compl

theorem own_support (μ : Measure (Q d)) (a : L d) :
    ∀ᵐ q ∂posteriorPortTilt μ a,gives a q := by
  have hm := ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff a).continuous.measurable
  unfold posteriorPortTilt
  refine (ae_withDensity_iff (hm.div measurable_const)).mpr ?_
  exact Eventually.of_forall fun q h he => h (by simp [he])

def Knows (Γ : SignedReports d) (s : Bool) (R : L d → L d → Prop) :=
  ∀ a, signedActualEdgeLaw d {a} ≠ 0 →
    ∀ b, ∀ᵐ q ∂posteriorPortTilt (Γ s : Measure _) a, gives b q → R a b

def Step (s : Bool) (R T : L d → L d → Prop) :=
  ∀ (t : PublicType) (i : Fin t.1) (x y : Fin t.1 → L d),
    wordRate d s t x ≠ 0 → wordRate d s t y ≠ 0 →
    (∀ k : OtherSlots i,R (x k) (y k)) → T (x i) (y i)

variable {n : ℕ}
abbrev Config (d : ℕ) {n : ℕ} (i : Fin n) := OtherSlots i → Q d

def supported (i : Fin n) (x : Fin n → L d) : Set (Config d i) :=
  {q | ∀ k : OtherSlots i, gives (x k) (q k)}

theorem support_meas (i : Fin n) (x : Fin n → L d) :
    MeasurableSet (supported i x) := by
  unfold supported
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun k => (gives_meas (x k)).preimage (measurable_pi_apply k))

theorem slot_ae (hb : CountableBayes d Γ) (t : PublicType) (i : Fin t.1) (x : Fin t.1 → L d)
    (hx : wordRate d s t x ≠ 0) (k : OtherSlots i) {P : Q d → Prop}
    (hp : ∀ᵐ q ∂posteriorPortTilt (Γ (!s) : Measure _) (x k), P q) :
    ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨t.1,x⟩,i⟩, P (q k) := by
  let μ (k : OtherSlots i) := posteriorPortTilt (Γ (!s) : Measure _) (x k)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
    posteriorPortTilt_probability _ _ (by rw [hb.bary]; exact native_word_live s t x hx k)
  exact (Measure.tendsto_eval_ae_ae (μ:=μ) (i:=k)).eventually hp

theorem port_support (hb : CountableBayes d Γ) {R T : L d → L d → Prop}
    (hR : ∀ a b,R a b → R b a) (hr : Knows Γ (!s) R) (hs : Step s R T)
    (f : PortReader d) (hm : ∀ n signs i,Measurable (f n signs i))
    (hf : PortBayes Γ s f) (t : PublicType) (i : Fin t.1) (x : Fin t.1 → L d)
    (hx : wordRate d s t x ≠ 0) (b : L d) :
    ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨t.1,x⟩,i⟩, gives b (f t.1 t.2 i q) → T (x i) b := by
  by_cases hd : T (x i) b
  · exact Eventually.of_forall fun _ _ => hd
  have h0 := hf t.1 t.2 i b (support_meas i x)
  have hz : (∑' y : Fin t.1 → L d,wordRate d s t y *
      (if y i = b then tiltedInputs Γ s ⟨⟨t.1,y⟩,i⟩ (supported i x) else 0)) = 0 := by
    apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
    intro y
    by_cases hy : wordRate d s t y = 0
    · rw [hy,zero_mul]
    split
    next h =>
      have hu : ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨t.1,y⟩,i⟩,
          ∀ k : OtherSlots i, gives (x k) (q k) → R (y k) (x k) :=
        ae_all_iff.mpr fun k => slot_ae hb t i y hy k (hr _ (native_word_live s t y hy k) _)
      have hs₀ : tiltedInputs Γ s ⟨⟨t.1,y⟩,i⟩ (supported i x) = 0 := by
        have hn : ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨t.1,y⟩,i⟩, q ∉ supported i x :=
          hu.mono fun q hq hv =>
            hd (h ▸ hs t i x y hx hy (fun k => hR _ _ (hq k (hv k))))
        simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hn
      exact (congrArg (wordRate d s t y * ·) hs₀).trans (mul_zero _)
    next => exact mul_zero _
  rw [hz] at h0
  have hz' := (mul_eq_zero.mp ((_root_.tsum_eq_zero_iff (α := ENNReal)).mp h0 x)).resolve_left hx
  have hM : Measurable (fun u => (compactPosteriorCoeff b (f t.1 t.2 i u) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp
      ((compactPosteriorCoeff b).continuous.measurable.comp (hm _ _ _))
  have hzero := (lintegral_eq_zero_iff hM).mp hz'
  have hfull : ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨t.1,x⟩,i⟩,q ∈ supported i x :=
    ae_all_iff.mpr fun k => slot_ae hb t i x hx k (own_support _ _)
  have he := (ae_restrict_iff' (support_meas i x)).mp hzero
  filter_upwards [he,hfull] with u hu hfu
  exact fun hne => (hne (ENNReal.coe_eq_zero.mp (hu hfu))).elim

#print axioms port_support

theorem knows_step (hb : CountableBayes d Γ) {R T : L d → L d → Prop}
    (hR : ∀ a b,R a b → R b a) (hr : Knows Γ (!s) R) (hs : Step s R T) :
    Knows Γ s T := by
  intro a ha b
  by_cases h : T a b
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨f,hm,hf,hb'⟩ := hb.read s
  have hn : wordSocketLaw ((nativeLiteralWordSides d).law s) {a} ≠ 0 := by
    rw [(nativeLiteralWordSides d).same s]
    change realSignedSocketIntensity d {a} ≠ 0
    rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne') ha
  rw [hf _ ha,ae_iff]
  simp only [not_imp,h,not_false_eq_true,and_true]
  rw [Measure.sum_apply _ (gives_meas b)]
  apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
  rintro ⟨⟨n,x⟩,i⟩
  let t : PublicType := ⟨n,publicSigns s ⟨n,x⟩⟩
  rw [_root_.smul_apply,smul_eq_mul,markContinuation_mass _ _ hn]
  split
  next he =>
    change x i = a at he
    by_cases hw : wordRate d s t x = 0
    · have hν : (nativeLiteralWordSides d).law s {⟨n,x⟩} = 0 := by
        simpa only [wordRate,t,ite_true] using hw
      simp [hν]
    rw [Measure.map_apply (hm _ _ _) (gives_meas b)]
    apply mul_eq_zero_of_right
    have hu := port_support hb hR hr hs f hm hb' t i x hw b
    have hu' : ∀ᵐ q ∂tiltedInputs Γ s ⟨⟨n,x⟩,i⟩, ¬gives b (f n t.2 i q) :=
      hu.mono fun q hq hv => h (he ▸ hq hv)
    rw [ae_iff] at hu'
    simpa only [not_not] using! hu'
  next => exact zero_mul _

#print axioms knows_step
end Response.SATModel.ReverseReport.Reveal
