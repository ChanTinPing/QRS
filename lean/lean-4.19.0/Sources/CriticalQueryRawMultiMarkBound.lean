module

public import CriticalQueryAttachedRawMark
@[expose] public section

/-! Dropping a multi-mark batch and matching the singleton intensities
costs only its size-weighted rare mass and the signed marginal errors. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]

omit [DecidableEq A] in
theorem halfMassL1_triangle (P Q R : FiniteLaw A) :
    halfMassL1 P R≤halfMassL1 P Q+halfMassL1 Q R := by
  unfold halfMassL1
  rw [←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun a _=>abs_sub_le (P.mass a) (Q.mass a) (R.mass a))) (by norm_num)

omit [DecidableEq A] in
theorem halfMassL1_le_of_EventTV (P Q : FiniteLaw A) (E : ℝ) (hE : EventTVBound P.mass Q.mass E) :
    halfMassL1 P Q≤E := by
  classical
  let f := fun a=>P.mass a-Q.mass a
  let S := (univ : Finset A).filter (fun a=>0≤f a)
  have hT : ∑ a,f a=0 := by unfold f; rw [sum_sub_distrib,P.total,Q.total,sub_self]
  have he : (∑ a,|f a|)=2*(∑ a∈S,f a) := by
    calc
      _ = ∑ a,(2*(if 0≤f a then f a else 0)-f a) := by
        apply sum_congr rfl
        intro a _
        by_cases h : 0≤f a
        · rw [abs_of_nonneg h,ite_eq_left h]; ring
        · rw [abs_of_neg (lt_of_not_ge h),ite_eq_right h]; ring
      _ = _ := by rw [sum_sub_distrib,hT,sub_zero,←mul_sum,←sum_filter]
  have h := hE S
  rw [←sum_sub_distrib] at h
  change |∑ a∈S,f a|≤E at h
  unfold halfMassL1
  change (∑ a,|f a|)/2≤E
  rw [he]
  exact (show 2*(∑ a∈S,f a)/2≤|∑ a∈S,f a| from by
    rw [mul_comm,mul_div_cancel_right₀ _ (by norm_num)]
    exact le_abs_self _).trans h

theorem halfMassL1_mapLaw_contraction (P Q : FiniteLaw Z) (f : Z→A) :
    halfMassL1 (mapLaw P f) (mapLaw Q f)≤halfMassL1 P Q := by
  apply halfMassL1_le_of_EventTV
  exact eventTVBound_pushMass (eventTV_of_halfMassL1 P Q) f

theorem halfMassL1_maps_same_sample (P : FiniteLaw Z) (f g : Z→A) :
    halfMassL1 (mapLaw P f) (mapLaw P g)≤probability P (fun z=>f z≠g z) := by
  classical
  apply halfMassL1_le_of_EventTV
  intro S
  change |(∑ a∈S,pushMass f P.mass a)-(∑ a∈S,pushMass g P.mass a)|≤_
  rw [eventMass_pushMass,eventMass_pushMass,sum_filter,sum_filter,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold probability
  exact sum_le_sum fun z _=>by
    by_cases h : f z=g z
    · simp [h]
    · by_cases hf : f z∈S <;> by_cases hg : g z∈S <;> simp [h,hf,hg,abs_of_nonneg (P.nonneg z),P.nonneg]

def soleMark (H : Finset A) : Option A :=
  if h : ∃ a,H={a} then some h.choose else none

theorem soleMark_some_iff (H : Finset A) (a : A) : soleMark H=some a ↔ H={a} := by
  unfold soleMark
  split
  · rename_i h
    constructor
    · intro he; exact (Option.some.inj he) ▸ h.choose_spec
    · intro he
      have hx : h.choose=a := by
        have hh : ({h.choose} : Finset A)={a} := h.choose_spec.symm.trans he
        simpa using hh
      exact congrArg some hx
  · rename_i hn
    simp only [reduceCtorEq,false_iff]
    exact fun h=>hn ⟨a,h⟩

def singletonMark : Option A→Finset A
  | none => ∅
  | some a => {a}

theorem differs_from_soleMark_iff (H : Finset A) :
    H≠singletonMark (soleMark H) ↔ 2≤H.card := by
  unfold soleMark
  split
  · rename_i h
    have he : H=singletonMark (some h.choose) := h.choose_spec
    constructor
    · intro hv; exact (hv he).elim
    · intro hb; have ht := congrArg Finset.card h.choose_spec; rw [card_singleton] at ht; omega
  · rename_i hn
    simp only [singletonMark]
    constructor
    · intro h
      have h0 : 0<H.card := card_pos.mpr (ne_empty_iff_nonempty.mp h)
      have h1 : H.card≠1 := fun hs=>hn (card_eq_one.mp hs)
      omega
    · intro h h0
      subst H
      simp at h

def trueMarkRate (P : FiniteLaw (Finset A)) (a : A) := probability P (fun H=>a∈H)

def markMultiWeight (P : FiniteLaw (Finset A)) : ℝ :=
  ∑ H,if 2≤H.card then P.mass H*(H.card:ℝ) else 0

theorem trueMarkRate_minus_single (P : FiniteLaw (Finset A)) (a : A) : trueMarkRate P a-(mapLaw P soleMark).mass (some a)=
      ∑ H,if a∈H ∧ 2≤H.card then P.mass H else 0 := by
  classical
  unfold trueMarkRate probability mapLaw pushMass
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro H _
  rw [if_congr (soleMark_some_iff H a) rfl rfl]
  by_cases ha : a∈H
  · by_cases hb : H={a}
    · simp [hb]
    · have h0 := card_pos.mpr (show H.Nonempty from ⟨a,ha⟩)
      have hN : H.card≠1 := by
        intro hp
        obtain ⟨a',ha'⟩ := card_eq_one.mp hp
        have hh : a=a' := by simpa only [ha',mem_singleton] using ha
        exact hb (ha'.trans (congrArg singleton hh.symm))
      have hTwo : 2≤H.card := by omega
      simp [ha,hb,hTwo]
  · have hb : H≠{a} := fun h=>ha (by simp [h])
    simp [ha,hb]


theorem mark_singleton_loss_sum (P : FiniteLaw (Finset A)) :
    ∑ a,(trueMarkRate P a-(mapLaw P soleMark).mass (some a))=markMultiWeight P := by
  classical
  simp_rw [trueMarkRate_minus_single]
  rw [sum_comm]
  unfold markMultiWeight
  apply sum_congr rfl
  intro H _
  by_cases h : 2≤H.card
  · simp only [h,and_true,ite_true,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    ring
  · simp [h]

omit [DecidableEq A] in
theorem option_halfMassL1_into_hazard (P Q : FiniteLaw (Option A)) :
    halfMassL1 P Q≤hazardL1 (fun a=>P.mass (some a)) (fun a=>Q.mass (some a)) := by
  have hP := P.total
  have hQ := Q.total
  rw [Fintype.sum_option] at hP hQ
  have h : P.mass none-Q.mass none= -∑ a,(P.mass (some a)-Q.mass (some a)) := by
    rw [sum_sub_distrib]
    linarith only [hP,hQ]
  unfold halfMassL1 hazardL1
  rw [Fintype.sum_option,h,abs_neg]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    linarith only [abs_sum_le_sum_abs (fun a=>P.mass (some a)-Q.mass (some a)) univ])

omit [DecidableEq A] in
theorem probability_multi_mark_le_weight (P : FiniteLaw (Finset A)) :
    probability P (fun H=>2≤H.card)≤markMultiWeight P/2 := by
  unfold probability markMultiWeight
  rw [sum_div]
  apply sum_le_sum
  intro H _
  by_cases h : 2≤H.card
  · rw [ite_eq_left h,ite_eq_left h]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (P.nonneg H)
  · rw [ite_eq_right h,ite_eq_right h,zero_div]

theorem maximal_mark_step_from_marginals (P : FiniteLaw (Finset A)) (w : A→ℝ)
    (hw : ∀ a,0≤w a) (hs : (∑ a,w a)≤1) :
    halfMassL1 P (mapLaw (categoricalHazard w hw hs) singletonMark)≤
      hazardL1 (trueMarkRate P) w+(3/2)*markMultiWeight P := by
  classical
  let Q := categoricalHazard w hw hs
  let R := mapLaw P soleMark
  let raw := mapLaw Q singletonMark
  let clip := mapLaw R singletonMark
  have hClip : halfMassL1 P clip≤probability P (fun H=>2≤H.card) := by
    have h := halfMassL1_maps_same_sample P id (singletonMark ∘ soleMark)
    have hID : mapLaw P id=P := by
      apply finite_law_eq_of_path_means
      intro f
      rw [pathMean_mapLaw]
      rfl
    have hMap : mapLaw P (singletonMark ∘ soleMark)=clip := by
      apply finite_law_eq_of_path_means
      intro f
      unfold clip R
      rw [pathMean_mapLaw,pathMean_mapLaw,pathMean_mapLaw]
      rfl
    rw [hID,hMap] at h
    apply h.trans_eq
    unfold probability
    apply sum_congr rfl
    intro H _
    by_cases hH : 2≤H.card
    · have hh := (differs_from_soleMark_iff H).mpr hH
      rw [ite_eq_left hH,ite_eq_left (show id H≠(singletonMark ∘ soleMark) H from hh)]
    · have hh := fun h=>(hH ((differs_from_soleMark_iff H).mp h))
      rw [ite_eq_right hH,ite_eq_right (show ¬id H≠(singletonMark ∘ soleMark) H from hh)]
  have hSome : halfMassL1 R Q≤hazardL1 (trueMarkRate P) w+markMultiWeight P := by
    refine (option_halfMassL1_into_hazard R Q).trans ?_
    unfold hazardL1
    rw [←mark_singleton_loss_sum P,←sum_add_distrib]
    apply sum_le_sum
    intro a _
    have ha : 0≤trueMarkRate P a-R.mass (some a) := by
      unfold R
      rw [trueMarkRate_minus_single]
      exact sum_nonneg fun H _=>by split; exact P.nonneg H; exact le_rfl
    change |R.mass (some a)-w a|≤|trueMarkRate P a-w a|+(trueMarkRate P a-R.mass (some a))
    have h := abs_sub_le (R.mass (some a)) (trueMarkRate P a) (w a)
    rw [abs_sub_comm (R.mass (some a)) (trueMarkRate P a),abs_of_nonneg ha,add_comm] at h
    exact h
  have h := (halfMassL1_triangle P clip raw).trans
    (add_le_add (hClip.trans (probability_multi_mark_le_weight P))
      ((halfMassL1_mapLaw_contraction R Q singletonMark).trans hSome))
  change halfMassL1 P raw≤_
  exact h.trans_eq (by ring)

#print axioms halfMassL1_maps_same_sample
#print axioms maximal_mark_step_from_marginals
end
end JSP960.CriticalQuery.Predictable
