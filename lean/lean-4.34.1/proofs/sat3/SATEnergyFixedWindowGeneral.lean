module

public import SATEnergyFixedWindowQueue
public import SATEnergySplitHighDegreeWords
public import SATEnergyWordPortDisintegrate
public import SATEnergyProjectedWordSockets
@[expose] public section

/-! A complete fixed-radius window with *no degree bound*. An atom
carries the exact sequence terminating at its first empty queue. The
number of steps is unbounded, so normalization does not follow merely
by summing the fixed-length laws. Instead, clear one finite generation
at a time. No tail moment assumption is needed. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X : Type}
abbrev Item (X : Type) := Bool × X × ℕ

theorem all_windows (r : ℕ) (P : Queue X → Prop)
    (empty : P (some []))
    (step : ∀ q, q ≠ some [] → (∀ p, P (expand r q p)) → P q) :
    P none := by
  have layer (D : ℕ) (l : List (Item X)) (hl : ∀ z ∈ l, z.2.2 ≤ D) : P (some l) := by
    induction D generalizing l with
    | zero =>
      induction l with
      | nil => exact empty
      | cons a l ih =>
        obtain ⟨s,w,j⟩ := a
        have hj : j = 0 := Nat.eq_zero_of_le_zero (hl _ List.mem_cons_self)
        subst j
        exact step _ (by simp) (fun _ => ih (fun z h => hl z (List.mem_cons_of_mem _ h)))
    | succ D ih =>
      suffices hp : ∀ (a b : List (Item X)), (∀ z ∈ a, z.2.2 ≤ D+1) →
          (∀ z ∈ b, z.2.2 ≤ D) → P (some (a ++ b)) by
        simpa using hp l [] hl (by simp)
      intro a
      induction a with
      | nil => intro b _ hb; exact ih b hb
      | cons a l ihl =>
        intro b ha hb
        obtain ⟨s,w,j⟩ := a
        have hj : j ≤ D+1 := ha _ List.mem_cons_self
        have htail := fun z (h : z ∈ l) => ha z (List.mem_cons_of_mem _ h)
        apply step _ (by simp)
        intro p
        cases j with
        | zero => exact ihl b htail hb
        | succ j =>
          simp only [List.cons_append,expand,List.append_assoc]
          apply ihl _ htail
          intro z hz
          rcases List.mem_append.mp hz with h|h
          · exact hb z h
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
            exact Nat.le_of_succ_le_succ hj
  apply step _ (by simp)
  intro p
  apply layer r
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact le_rfl

def terminal (r : ℕ) : Queue X → List (AtWordPort X) → Prop
  | q, [] => q = some []
  | q, p::l => q ≠ some [] ∧ terminal r (expand r q p) l

variable [Countable X] (K : Queue X → Measure (AtWordPort X)) (r : ℕ)

def complete (q : Queue X) : Measure (List (AtWordPort X)) :=
  Measure.sum fun l : List (AtWordPort X) =>
    (if terminal r q l then law K (expand r) l.length q {l} else 0) • Measure.dirac l

omit [Countable X] in
theorem complete_atom (q : Queue X) (l : List (AtWordPort X)) :
    complete K r q {l} =
      if terminal r q l then law K (expand r) l.length q {l} else 0 := by
  rw [complete,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single l]
  · rw [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · intro z hz
    rw [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hz]

theorem complete_empty : complete K r (some []) = Measure.dirac [] := by
  apply Measure.ext_of_singleton
  intro l
  cases l <;> simp [complete_atom, terminal, law,Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem complete_cons (q : Queue X) (hq : q ≠ some []) :
    complete K r q =
      Measure.sum (fun p : AtWordPort X => K q {p} •
        Measure.map (List.cons p) (complete K r (expand r q p))) := by
  apply Measure.ext_of_singleton
  intro l
  rw [complete_atom,Measure.sum_apply _ (measurableSet_singleton _)]
  cases l with
  | nil =>
    simp only [terminal,hq,ite_false]
    symm
    apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
    intro z
    rw [_root_.smul_apply,smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (List.cons z) ⁻¹' {[]} = (∅ : Set (List (AtWordPort X))) := by ext; simp
    rw [he,measure_empty,mul_zero]
  | cons y l =>
    rw [tsum_eq_single y]
    · rw [_root_.smul_apply,smul_eq_mul,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have he : (List.cons y) ⁻¹' {y :: l} = {l} := by ext; simp
      rw [he,complete_atom,List.length_cons,mass_cons]
      simp only [terminal,ne_eq,hq,not_false_eq_true,true_and,mul_ite,mul_zero]
    · intro z hz
      rw [_root_.smul_apply,smul_eq_mul,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have he : (List.cons z) ⁻¹' {y :: l} = (∅ : Set (List (AtWordPort X))) := by ext; simp [hz]
      rw [he,measure_empty,mul_zero]

theorem complete_probability (hK : ∀ s, IsProbabilityMeasure (K s)) :
    IsProbabilityMeasure (complete K r none) := by
  refine all_windows r (fun q => IsProbabilityMeasure (complete K r q)) ?_ ?_
  · rw [complete_empty]; infer_instance
  intro q hq ih
  constructor
  rw [complete_cons K r q hq,Measure.sum_apply _ MeasurableSet.univ]
  have h (p : AtWordPort X) : (K q {p} • Measure.map (List.cons p)
      (complete K r (expand r q p))) Set.univ = K q {p} := by
    let := ih p
    rw [_root_.smul_apply,smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ,measure_univ,mul_one]
  simp_rw [h]
  let := hK q
  simpa only [Set.indicator_univ,measure_univ] using
    ((K q).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ)

#print axioms complete_probability
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Convergence in total variation across all complete finite windows
of the same radius, with no uniform bound on their number of vertices.
Fixed-length transcript convergence is enough; a terminal atom is
tested at its own length and normalization controls the discarded tail. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X : Type} [Countable X] (K : Queue X → Measure (AtWordPort X))
    (P : ℕ → Queue X → Measure (AtWordPort X)) (r : ℕ)

theorem complete_tv (hK : ∀ s, IsProbabilityMeasure (K s))
    (hP : ∀ n s, IsProbabilityMeasure (P n s))
    (lim : ∀ k, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ E : Set (List (AtWordPort X)),
      |(law (P n) (expand r) k none).real E - (law K (expand r) k none).real E| < η)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set (List (AtWordPort X)),
      |(complete (P n) r none).real E - (complete K r none).real E| < ε := by
  let _ := complete_probability K r hK
  let _ : ∀ n, IsProbabilityMeasure (complete (P n) r none) :=
    fun n => complete_probability (P n) r (hP n)
  have ha (l : List (AtWordPort X)) (hl : 0 < (complete K r none).real {l}) :
      Tendsto (fun n => (complete (P n) r none).real {l}) atTop
        (𝓝 ((complete K r none).real {l})) := by
    by_cases h : terminal r none l
    · apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [lim l.length η hη] with n hn
      simpa only [Real.dist_eq,Measure.real,complete_atom,ite_eq_left h] using hn {l}
    · simp [Measure.real,complete_atom,h] at hl
  have hall := CensusReturn.fixedWindow_events_of_positive_atoms
    (complete K r none) (fun n => complete (P n) r none) ha he
  filter_upwards [hall] with n hn E
  exact hn E (Set.to_countable E).measurableSet

#print axioms complete_tv
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Removing the degree cutoff. Every *particular* complete transcript
is eventually no less likely under splitting: every short word still has
all its old mass, and the socket denominator is unchanged. Normalization
upgrades this one-sided comparison to TV without an arity-moment bound. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

section
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
theorem tv_of_lower_atoms (μ : Measure Ω) (ν : ℕ → Measure Ω)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (ν n)]
    (lower : ∀ x, ∀ᶠ n : ℕ in atTop, μ {x} ≤ ν n {x})
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set Ω, |(ν n).real E - μ.real E| < ε := by
  obtain ⟨F,_,hF⟩ := CensusReturn.exists_positive_window_witness μ he
  have hp : ∀ᶠ n : ℕ in atTop, ∀ x ∈ F, μ {x} ≤ ν n {x} :=
    (eventually_all_finset F).mpr fun x _ => lower x
  filter_upwards [hp] with n hn
  have hd (E : Set Ω) : μ.real E - (ν n).real E < ε := by
    let H := F.filter (fun x => x ∈ E)
    have hsub : (↑H : Set Ω) ⊆ E := fun _ h => (Finset.mem_filter.mp h).2
    have hs : E ⊆ (↑H : Set Ω) ∪ (↑F : Set Ω)ᶜ := by
      intro x hx
      by_cases h : x ∈ F
      · exact Or.inl (Finset.mem_filter.mpr ⟨h,hx⟩)
      · exact Or.inr h
    have hm : μ.real (↑H : Set Ω) ≤ (ν n).real (↑H : Set Ω) := by
      rw [← sum_measureReal_singleton H (μ := μ),← sum_measureReal_singleton H (μ := ν n)]
      exact Finset.sum_le_sum fun x hx => ENNReal.toReal_mono (measure_ne_top _ _)
        (hn x (Finset.mem_filter.mp hx).1)
    have h₁ := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    have h₂ := hm.trans (measureReal_mono hsub)
    linarith
  intro E
  have h := hd Eᶜ
  rw [measureReal_compl (Set.to_countable E).measurableSet,
    measureReal_compl (Set.to_countable E).measurableSet] at h
  have h₁ : μ.real Set.univ = 1 := by simp [Measure.real]
  have h₂ : (ν n).real Set.univ = 1 := by simp [Measure.real]
  rw [abs_lt]
  exact ⟨by linarith [hd E],by linarith⟩
end

variable {X : Type} [Countable X]

theorem complete_lower (K : Queue X → Measure (AtWordPort X))
    (P : ℕ → Queue X → Measure (AtWordPort X))
    (lower : ∀ q p, ∀ᶠ n : ℕ in atTop, K q {p} ≤ P n q {p})
    (r : ℕ) (q : Queue X) (l : List (AtWordPort X)) :
    ∀ᶠ n : ℕ in atTop, complete K r q {l} ≤ complete (P n) r q {l} := by
  have hp : ∀ᶠ n : ℕ in atTop, law K (expand r) l.length q {l} ≤
      law (P n) (expand r) l.length q {l} := by
    induction l generalizing q with
    | nil => exact Eventually.of_forall fun _ => by simp [law]
    | cons x l ih =>
      filter_upwards [lower q x,ih (expand r q x)] with n hn ht
      rw [List.length_cons,mass_cons,mass_cons]
      exact mul_le_mul hn ht bot_le bot_le
  filter_upwards [hp] with n hn
  rw [complete_atom,complete_atom]
  split <;> first | exact hn | exact le_rfl

variable [MeasurableSpace X] [MeasurableSingletonClass X]
theorem split_atom_ge (μ : Measure (CountedReport X)) (D : ℕ) (w : CountedReport X)
    (h : w.1 ≤ D) : μ {w} ≤ splitLargeWordLaw μ D {w} := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hs := measurableSet_singleton w
  rw [← lintegral_indicator_one (μ := μ) hs,splitLargeWordLaw,
    Measure.bind_apply hs (splitLargeWord_measurable D).aemeasurable]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ ({w} : Set (CountedReport X))
  · have hw : y = w := hy
    subst y
    simp [splitLargeWord,h,Measure.dirac_apply' _ hs]
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

theorem split_mark_ge (μ : Measure (CountedReport X)) (a : X) (p : AtWordPort X) :
    ∀ᶠ D : ℕ in atTop, markContinuation μ a {p} ≤ markContinuation (splitLargeWordLaw μ D) a {p} := by
  filter_upwards [eventually_ge_atTop p.1.1] with D hD
  by_cases hn : wordSocketLaw μ {a} = 0
  · simp only [markContinuation,splitLargeWordLaw_preserves_sockets,ite_eq_left hn,le_refl]
  have hp : wordSocketLaw (splitLargeWordLaw μ D) {a} ≠ 0 := by
    rwa [splitLargeWordLaw_preserves_sockets]
  rw [markContinuation_mass _ _ hn,markContinuation_mass _ _ hp,splitLargeWordLaw_preserves_sockets]
  split
  · apply ENNReal.div_le_div_right
    exact split_atom_ge μ D p.1 hD
  · exact le_rfl

#print axioms tv_of_lower_atoms
#print axioms complete_lower
#print axioms split_mark_ge
end Response.SATModel.EnergyBridge.WindowTrace
end

/-! Coarsening a countable alphabet. The child comparison needs
isolation of the *incoming* symbol, not of its siblings. For any fixed
complete atom only finitely many such symbols appear. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X Y : Type}

def castQueue (f : X → Y) : Queue X → Queue Y :=
  Option.map (List.map (fun z => (z.1,f z.2.1,z.2.2)))

theorem cast_expand (f : X → Y) (r : ℕ) (q : Queue X) (p : AtWordPort X) :
    castQueue f (expand r q p) = expand r (castQueue f q) (projectWordPort f p) := by
  match q with
  | none => simp [castQueue,expand,projectWordPort,rawRead,children, List.map_map,Function.comp_def]
  | some [] => rfl
  | some ((_,_,0)::_) => rfl
  | some ((s,a,j+1)::tail) =>
    simp [castQueue,expand,projectWordPort,rawRead,children,List.map_map,Function.comp_def]

theorem cast_terminal (f : X → Y) (r : ℕ) (q : Queue X) (l : List (AtWordPort X)) :
    terminal r (castQueue f q) (l.map (projectWordPort f)) ↔ terminal r q l := by
  have h (s : Queue X) : castQueue f s = some [] ↔ s = some [] := by
    cases s <;> simp [castQueue]
  induction l generalizing q with
  | nil => exact h q
  | cons p l ih =>
    rw [List.map_cons,terminal,terminal,← cast_expand]
    exact and_congr (not_congr (h q)) (ih _)

theorem map_mark_ge [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (f : X → Y) (μ : Measure (CountedReport X)) (a : X)
    (ha : ∀ x, f x = f a → x = a) (p : AtWordPort X) :
    markContinuation μ a {p} ≤
      markContinuation (Measure.map (rawRead f) μ) (f a) {projectWordPort f p} := by
  have hf : Measurable f := measurable_of_countable _
  have he : wordSocketLaw (Measure.map (rawRead f) μ) {f a} = wordSocketLaw μ {a} := by
    have hpre : f ⁻¹' {f a} = {a} := by ext x; exact ⟨ha x,fun hx => congrArg f hx⟩
    rw [wordSocketLaw_project hf,Measure.map_apply hf (measurableSet_singleton _),hpre]
  by_cases hn : wordSocketLaw μ {a} = 0
  · rw [markContinuation,markContinuation,he,ite_eq_left hn,ite_eq_left hn]
    by_cases heq : defaultWordPort a = p
    · subst p
      have hdef : projectWordPort f (defaultWordPort a) = defaultWordPort (f a) := rfl
      simp [hdef,Measure.dirac_apply' _ (measurableSet_singleton _)]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _),heq]
  have hp : wordSocketLaw (Measure.map (rawRead f) μ) {f a} ≠ 0 := by rwa [he]
  rw [markContinuation_mass _ _ hn,markContinuation_mass _ _ hp,he]
  by_cases heq : atPortLabel p = a
  · have hfp : atPortLabel (projectWordPort f p) = f a := congrArg f heq
    rw [ite_eq_left heq,ite_eq_left hfp]
    apply ENNReal.div_le_div_right
    let _ : MeasurableSingletonClass (CountedReport Y) := countedReport_singleton
    rw [Measure.map_apply (rawRead_meas hf) (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  · rw [ite_eq_right heq]
    exact bot_le

variable [Countable X] {Yₙ : ℕ → Type} [∀ n, Countable (Yₙ n)]
    (f : ∀ n, X → Yₙ n) (K : Queue X → Measure (AtWordPort X))
    (P : ∀ n, Queue (Yₙ n) → Measure (AtWordPort (Yₙ n)))

theorem cast_complete_lower
    (lower : ∀ q p, ∀ᶠ n : ℕ in atTop, K q {p} ≤ P n (castQueue (f n) q) {projectWordPort (f n) p})
    (r : ℕ) (q : Queue X) (l : List (AtWordPort X)) :
    ∀ᶠ n : ℕ in atTop, complete K r q {l} ≤
      complete (P n) r (castQueue (f n) q) {l.map (projectWordPort (f n))} := by
  have hp : ∀ᶠ n : ℕ in atTop, law K (expand r) l.length q {l} ≤
      law (P n) (expand r) l.length (castQueue (f n) q) {l.map (projectWordPort (f n))} := by
    induction l generalizing q with
    | nil => exact Eventually.of_forall fun _ => by simp [law,Measure.dirac_apply' _ (measurableSet_singleton _)]
    | cons x l ih =>
      filter_upwards [lower q x,ih (expand r q x)] with n hn ht
      rw [List.length_cons,List.map_cons,mass_cons,mass_cons,← cast_expand]
      exact mul_le_mul hn ht bot_le bot_le
  filter_upwards [hp] with n hn
  rw [complete_atom,complete_atom,List.length_map]
  by_cases h : terminal r q l
  · rw [ite_eq_left h,ite_eq_left ((cast_terminal (f n) r q l).mpr h)]
    exact hn
  · rw [ite_eq_right h]
    exact bot_le

variable (g : ∀ n, Yₙ n → X)

omit [Countable X] [∀ n, Countable (Yₙ n)] in
theorem decode_atom (back : ∀ x, ∀ᶠ n : ℕ in atTop, g n (f n x) = x)
    (l : List (AtWordPort X)) : ∀ᶠ n : ℕ in atTop,
      (l.map (projectWordPort (f n))).map (projectWordPort (g n)) = l := by
  have one (p : AtWordPort X) : ∀ᶠ n : ℕ in atTop,
      projectWordPort (g n) (projectWordPort (f n) p) = p := by
    obtain ⟨⟨m,w⟩,j⟩ := p
    have h : ∀ᶠ n : ℕ in atTop, ∀ i, g n (f n (w i)) = w i :=
      eventually_all.mpr (fun i => back (w i))
    filter_upwards [h] with n hn
    change (⟨⟨m,fun i => g n (f n (w i))⟩,j⟩ : AtWordPort X) = _
    rw [show (fun i => g n (f n (w i))) = w from funext hn]
  induction l with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons p l ih =>
    filter_upwards [one p,ih] with n hn ht
    rw [List.map_cons,List.map_cons,hn,ht]

theorem decoded_tv
    (hK : ∀ q, IsProbabilityMeasure (K q))
    (hP : ∀ n q, IsProbabilityMeasure (P n q))
    (lower : ∀ q p, ∀ᶠ n : ℕ in atTop, K q {p} ≤ P n (castQueue (f n) q) {projectWordPort (f n) p})
    (back : ∀ x, ∀ᶠ n : ℕ in atTop, g n (f n x) = x)
    (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set (List (AtWordPort X)),
      |(complete (P n) r none).real (List.map (projectWordPort (g n)) ⁻¹' E) -
       (complete K r none).real E| < ε := by
  let μ := complete K r none
  let Q := fun n => complete (P n) r none
  let π := fun n => List.map (projectWordPort (g n))
  let ν := fun n => Measure.map (π n) (Q n)
  have hm : ∀ n, Measurable (π n) := fun _ => measurable_of_countable _
  let _ : IsProbabilityMeasure μ := complete_probability K r hK
  let _ : ∀ n, IsProbabilityMeasure (Q n) := fun n => complete_probability (P n) r (hP n)
  let _ : ∀ n, IsProbabilityMeasure (ν n) := fun n => (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance
  have ha (l : List (AtWordPort X)) : ∀ᶠ n : ℕ in atTop, μ {l} ≤ ν n {l} := by
    filter_upwards [cast_complete_lower f K P lower r none l, decode_atom f g back l] with n hn hd
    dsimp only [ν]
    rw [Measure.map_apply (hm n) (measurableSet_singleton _)]
    exact hn.trans (measure_mono (Set.singleton_subset_iff.mpr hd))
  filter_upwards [tv_of_lower_atoms μ ν ha he] with n hn E
  specialize hn E
  dsimp only [ν] at hn
  rw [Measure.real,Measure.map_apply (hm n) (Set.to_countable E).measurableSet] at hn
  exact hn

#print axioms decoded_tv

#print axioms cast_complete_lower
#print axioms map_mark_ge
end Response.SATModel.EnergyBridge.WindowTrace
end
