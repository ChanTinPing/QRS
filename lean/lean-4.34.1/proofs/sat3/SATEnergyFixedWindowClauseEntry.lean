module

public import SATEnergyFixedWindowSocket
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/- Resident -/

/-! Finite port comparison at fixed genuine clause, before the
conditional marked laws and random slot permutation are integrated. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 480000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest
def masked {k : ℕ} (i : Fin 3) (T : Fin k → Cyl) (j : Fin 3) : Cyl :=
  if j.val ≠ i.val then if h : j.val < k then T ⟨j.val,h⟩ else .any else .any
def gate3 (k : ℕ) (P : RootGate) (i : Fin 3) (w : SignedClauseWorld) :=
  clauseGate k P (w,i.val)
def cost3 (t : Cyl) (i : Fin 3) (w : SignedClauseWorld) :=
  ∫ z, testPair t (resident w i z) ∂stack.prod stack
def value3 {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (i : Fin 3) (w : SignedClauseWorld) :=
  if gate3 k P i w then ∏ j, integralVar (masked i T j) (initialInput w j) else 0

theorem resident_m (i : Fin 3) :
    Measurable (fun z : SignedClauseWorld × Two => resident z.1 i z.2) := by
  have hf : Measurable (fun w : SignedClauseWorld => literalClauseFront i w.1) :=
    (literalFront_rooted_preserving i).measurable.comp measurable_fst
  have hg : Measurable (fun t : Bool × LiteralEdgeWorld × PairSeed => plant t.1 t.2.1 t.2.2) := by
    apply measurable_from_prod_countable_right
    intro s
    exact plant_m s
  exact hg.comp ((((measurable_pi_apply i).comp measurable_snd).comp measurable_fst).prodMk
    ((hf.comp measurable_fst).prodMk (((measurable_of_finite (fun s : Signs => siblings s i)).comp
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
theorem cost3_m (t : Cyl) (i : Fin 3) : Measurable (cost3 t i) :=
  ((testPair_m t).comp (resident_m i)).stronglyMeasurable.integral_prod_right'.measurable
theorem local_read (w : SignedClauseWorld) (i : Fin 3) {k : ℕ} {P : RootGate} {T : Fin k → Cyl}
    (z : Two) (hh : (accept (.openWord k P T)).2 (resident w i z)) :
    gate3 k P i w = true ∧
    (∀ b, event (masked i T (otherPort i b))
      (graft (initialInput w (otherPort i b)) (if b then z.2 else z.1)) = 1) := by
  rw [accept] at hh
  obtain ⟨hk,hp,ht⟩ := hh
  constructor
  · unfold gate3 clauseGate Function.comp rootAccept
    rw [←ticket3_eq,←resident_ticket3 w i z,hk,hp]
    simp
  · intro b
    have he : (otherPort i b).val ≠ i.val := by
      intro h
      have eq : (if b then 2 else 1 : Fin 3) = 0 :=
        (frontOrder i).injective ((Fin.ext h).trans (frontOrder_head i).symm)
      cases b <;> simp at eq
    have hk' : 3=k := hk
    have h : (otherPort i b).val < k := hk' ▸ (otherPort i b).isLt
    rw [masked,ite_eq_left he,dite_eq_left h,event,← resident_child]
    exact ite_eq_left (ht b ⟨_,h⟩ rfl)

theorem erased_prod {k : ℕ} (w : SignedClauseWorld) (i : Fin 3) (T : Fin k → Cyl) :
    (∏ j,integralVar (masked i T j) (initialInput w j)) =
      integralVar (masked i T (otherPort i false)) (initialInput w (otherPort i false)) *
      integralVar (masked i T (otherPort i true)) (initialInput w (otherPort i true)) := by
  let f := fun j => integralVar (masked i T j) (initialInput w j)
  have he : f i = 1 := by simp [f,masked,integralVar,event,accept]
  have hs := Equiv.prod_comp (frontOrder i) f
  rw [Fin.prod_univ_three,frontOrder_head,he,one_mul] at hs
  exact hs.symm

theorem cost3_le {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (i : Fin 3) (w : SignedClauseWorld) :
    cost3 (.openWord k P T) i w ≤ value3 P T i w := by
  let f := fun b z => event (masked i T (otherPort i b))
    (graft (initialInput w (otherPort i b)) z)
  have hm (b) : Measurable (f b) := ((measurable_event _).comp graft_m).comp
    (measurable_const.prodMk measurable_id)
  have hl : Integrable (fun z => testPair (.openWord k P T) (resident w i z)) (stack.prod stack) :=
    bounded (((testPair_m _).comp (resident_m i)).comp (measurable_const.prodMk measurable_id))
      (fun _ => testPair_b _ _)
  unfold cost3 value3
  split
  next h =>
    rw [erased_prod]
    change _ ≤ (∫ z, f false z ∂stack) * (∫ z, f true z ∂stack)
    rw [← integral_prod_mul]
    refine integral_mono hl (bounded (((hm false).comp measurable_fst).mul
      ((hm true).comp measurable_snd)) (fun z => ?_)) ?_
    · exact ⟨mul_nonneg (event_b _ _).1 (event_b _ _).1,
        (mul_le_mul (event_b _ _).2 (event_b _ _).2 (event_b _ _).1 zero_le_one).trans_eq (one_mul _)⟩
    intro z
    change testPair (.openWord k P T) (resident w i z) ≤ f false z.1 * f true z.2
    unfold testPair
    split
    next ha =>
      have hr := (local_read w i z ha).2
      change (1:ℝ) ≤ f false z.1 * f true z.2
      simp only [show f false z.1 = 1 from hr false,show f true z.2 = 1 from hr true,one_mul,le_refl]
    exact mul_nonneg (event_b _ _).1 (event_b _ _).1
  next h =>
    have he (z) : testPair (.openWord k P T) (resident w i z) = 0 :=
      ite_eq_right (fun hh => h (local_read w i z hh).1)
    simp only [he,integral_zero,le_refl]

#print axioms cost3_le
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- Cost -/

/-! Retain any event of public entrance data. This is the
conditional-product inequality at the native clause root. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

theorem free_le (w : SignedClauseWorld) (i : Fin 3) : localValue .any w i ≤ 1 := by
  simp [localValue,fixInput,integralVar,event,accept]

theorem product3_le {k : ℕ} (T : Fin k → Cyl) (G : Fin k → UnitProbe) (i : Fin 3)
    (w : SignedClauseWorld)
    (h : ∀ j : Fin k, ∀ b : Fin 3,localValue (T j) w b ≤
      (G j (actualClauseNamedStream (w,b.val))).val) :
    (∏ j,localValue (masked i T j) w j) ≤
    trueClauseProduct (fun j => extendProbe G j.val) (w,i.val) := by
  rw [trueClauseProduct,Finset.prod_filter]
  refine Finset.prod_le_prod₀ (fun j _ => value_nn _ _ _) ?_
  intro j _
  simp only [masked,extendProbe]
  by_cases hx : j.val ≠ i.val
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hy : j.val < k
    · rw [dite_eq_left hy,dite_eq_left hy]
      exact h _ _
    · rw [dite_eq_right hy,dite_eq_right hy]
      exact free_le _ _
  · rw [ite_eq_right hx,ite_eq_right hx]
    exact free_le _ _

def Stable (B : Set SignedClauseWorld) : Prop :=
  ∀ p s r u, clauseLocalWarnings u = clauseLocalWarnings r →
    (((p,u),s) ∈ B ↔ ((p,r),s) ∈ B)

theorem gate3_stable (k : ℕ) (P : RootGate) (i : Fin 3)
    (p : BareTriple) (s : Signs) (r u : MarkedTriple)
    (h : clauseLocalWarnings u=clauseLocalWarnings r) :
    gate3 k P i ((p,u),s) = gate3 k P i ((p,r),s) := by
  have ht : ticket3 ((p,u),s) i = ticket3 ((p,r),s) i := by
    rw [ticket3_eq,ticket3_eq]
    exact congrArg (fun a => readNamedPhysicalPort (fun _ : Unit => a)
      (defaultWordPort (defaultSignedEdge 0)) ((),i.val))
      ((actualClauseDepthZero_eq_iff_localWarnings p s u r).mpr h)
  simp only [gate3,clauseGate,Function.comp_apply,← ticket3_eq,ht]

theorem masked_average {k : ℕ} (T : Fin k → Cyl) (P : RootGate)
    (i : Fin 3) (B : Set SignedClauseWorld) (hs : Stable B) :
    ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p, ∀ s : Signs,
    finiteReadMean (clauseLegalMeasure p) clauseLocalWarnings
      (fun u => B.indicator (value3 P T i) ((p,u),s)) (clauseLocalWarnings r) =
      B.indicator (fun w => if gate3 k P i w then ∏ j,localValue (masked i T j) w j else 0)
        ((p,r),s) := by
  filter_upwards [ae_all_iff.mpr fun z => factor z (masked i T)] with p hp
  filter_upwards [ae_all_iff.mpr hp] with r hr
  intro s
  let q := clauseLegalMeasure p
  let K := ProbabilityTheory.cond q (clauseLocalWarnings ⁻¹' {clauseLocalWarnings r})
  have ha : ∀ᵐ u ∂K, clauseLocalWarnings u=clauseLocalWarnings r :=
    ProbabilityTheory.ae_cond_mem ((measurableSet_singleton _).preimage bits_m)
  let w : SignedClauseWorld := ((p,r),s)
  let z := nativeMarked 0 w
  let f := fun u => score z (masked i T) ((p,u),s)
  have he := hr z s
  rw [finiteReadMean_eq_integral_cond,ite_eq_left (show nativeMarked 0 ((p,r),s) = z from rfl)] at he
  rw [finiteReadMean_eq_integral_cond]
  by_cases hb : w ∈ B
  · rw [Set.indicator_of_mem hb]
    by_cases hg : gate3 k P i w = true
    · rw [ite_eq_left hg]
      refine (integral_congr_ae (μ:=K) (g:=f) ?_).trans he
      filter_upwards [ha] with u hu
      unfold f
      rw [Set.indicator_of_mem ((hs p s r u hu).mpr hb),value3,score,gate3_stable k P i p s r u hu,
        same_marked hu]
      rw [ite_eq_left hg,ite_eq_left (show nativeMarked 0 ((p,r),s)=z from rfl)]
    · rw [ite_eq_right hg]
      refine (integral_congr_ae (μ:=K) (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [ha] with u hu
      rw [Set.indicator_of_mem ((hs p s r u hu).mpr hb),value3,gate3_stable k P i p s r u hu,
        ite_eq_right hg]
  · rw [Set.indicator_of_notMem hb]
    refine (integral_congr_ae (μ:=K) (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ha] with u hu
    exact Set.indicator_of_notMem (fun h => hb ((hs p s r u hu).mp h)) _

#print axioms masked_average
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- Sign -/

/-! Reroot the original signs and edge at any of the three positions.
No independence between the variable warnings and the adjacent flags
is invoked here. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 420000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev signLaw := Measure.pi (fun _ : Fin 3 => probeMeasure fairBitLaw)
abbrev signPairLaw := (probeMeasure fairBitLaw).prod (probeMeasure fairBitLaw)
abbrev signs3 := Bool × Bool × Bool
def orderSigns (i : Fin 3) (s : Signs) : signs3 := (s i,(siblings s i).2)
theorem orders (i : Fin 3) : Function.Bijective (orderSigns i) := by
  have h : ∀ i, (∀ a b,orderSigns i a = orderSigns i b → a=b) ∧
      ∀ y,∃ a, orderSigns i a = y := by decide
  exact ⟨fun _ _ => (h i).1 _ _,(h i).2⟩

theorem fair_scalar (s : Bool) : probeMeasure fairBitLaw {s} = ENNReal.ofReal (1/2) := by
  rw [probeMeasure_singleton_weight]
  cases s
  · unfold fairBitLaw booleanProbe; norm_num
  rfl

theorem signs_preserved (i : Fin 3) : MeasurePreserving (orderSigns i) signLaw
    ((probeMeasure fairBitLaw).prod signPairLaw) := by
  have hm := measurable_of_finite (orderSigns i)
  refine ⟨hm,Measure.ext_of_singleton ?_⟩
  intro x
  obtain ⟨s,rfl⟩ := (orders i).surjective x
  rw [Measure.map_apply hm (measurableSet_singleton _),
    show orderSigns i ⁻¹' {orderSigns i s} = {s} by ext a; exact (orders i).injective.eq_iff]
  have rect {A B : Type} (x : A) (y : B) : ({(x,y)} : Set (A × B)) = {x} ×ˢ {y} := by
    ext z; simp
  change signLaw {s} = (probeMeasure fairBitLaw).prod signPairLaw {(s i,s (frontOrder i 1),s (frontOrder i 2))}
  rw [rect,Measure.prod_prod,signPairLaw,rect,Measure.prod_prod,Measure.pi_singleton,
    Fin.prod_univ_three]
  simp only [fair_scalar,mul_assoc]

abbrev EdgeWithBits := LiteralEdgeWorld × signs3
abbrev edgeBitsLaw := rootedClauseWarningLaw.prod ((probeMeasure fairBitLaw).prod signPairLaw)
def reorder (i : Fin 3) : SignedClauseWorld → EdgeWithBits :=
  Prod.map (literalClauseFront i) (orderSigns i)

theorem reorder_preserved (i : Fin 3) : MeasurePreserving (reorder i) actualClauseSignedWordBase
    edgeBitsLaw := by
  let _ := base_prob
  exact measurePreserving_pair (literalFront_rooted_preserving i) (signs_preserved i)

#print axioms reorder_preserved
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
