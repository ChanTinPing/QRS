module

public import CriticalQuerySupercriticalPinnedPlainReference
public import CriticalQuerySupercriticalCutoffFaithfulness
public import CriticalQuerySupercriticalBallPin
public import CriticalQuerySeededReferenceConditionalLaw
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_seeded_conditioned_prefix_to_pgw
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hT0 : 0<T) (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le h1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
    EventTVBound (mapLaw Q out).mass
      (pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H).mass
      (Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+((roots.length:ℝ)+(H:ℝ)*μ)/T) := by
  intro μ P Q out U
  let L := pathLaw (forestPlantedVisibleKernel roots.length W μ (by dsimp [μ]; positivity)) [] H
  have hSum (K : FiniteLaw (Path (IntegerAction W) H)) :
      (∑ x∈U,K.mass x)=eventProb K (fun x=>x∈U) := by
    rw [seeded_eventProb_filter K (fun x=>x∈U)]
    congr 1
    ext a
    simp
  have hMap : (∑ x∈U,(mapLaw Q out).mass x)=
      ∑ y∈univ.filter (fun y=>out y∈U),Q.mass y := by
    rw [hSum]
    have he := reference_event_mapLaw Q out (fun x=>x∈U)
    change eventProb (mapLaw Q out) (fun x=>x∈U)=eventProb Q (fun x=>out x∈U) at he
    exact he.trans (seeded_eventProb_filter Q (fun x=>out x∈U))
  have hEq : (fun y=>seededPinClause A y ∧ y∈univ.filter (fun y=>out y∈U))=
      (fun y=>A (fun e : ↥Z=>y e.val)∧out y∈U) := by
    funext y
    simp [seededPinClause]
  change |(∑ x∈U,(mapLaw Q out).mass x)-∑ x∈U,L.mass x|≤_
  rw [hMap,hSum L]
  unfold Q
  rw [nativeConditionalFiniteLaw_event,hEq,seeded_pin_probability]
  exact native_seeded_reference_pins_to_plain_fixed_horizon R roots hRoots hND T W H hT0 hr hT hW
    q hq h1 Z hZ A hA U

theorem native_pgw_known_overflow_probability (s W H T : ℕ) (hT : 0<T) (μ : ℝ) (hμ : 0≤μ) :
    let L := pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H
    eventProb L (fun t=>T<seededReferenceKnown s W (finalHistory H [] t))≤((s:ℝ)+(H:ℝ)*μ)/T := by
  intro L
  have hM := native_seeded_pgw_known_horizon_mean s W H μ hμ []
  have hP :=
    (le_div_iff₀ (show (0:ℝ)<T by exact_mod_cast hT)).mpr (show
      eventProb L (fun t=>T<seededReferenceKnown s W (finalHistory H [] t))*T≤
        pathMean L (fun tr=>(seededReferenceKnown s W (finalHistory H [] tr):ℝ)) from by
      unfold eventProb pathMean
      rw [sum_mul]
      apply sum_le_sum
      intro t _
      by_cases ht : T<seededReferenceKnown s W (finalHistory H [] t)
      · simp only [ht,ite_true]
        apply mul_le_mul_of_nonneg_left _ (L.nonneg _)
        exact_mod_cast ht.le
      · simp only [ht,ite_false,zero_mul]
        exact mul_nonneg (L.nonneg _) (Nat.cast_nonneg _))
  exact hP.trans (div_le_div_of_nonneg_right hM (Nat.cast_nonneg _))

theorem native_seeded_actual_cap_overflow_probability
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hT0 : 0<T) (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A)
    (d : V) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le h1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    eventProb Q (fun x=>T<(seededReferenceState R roots (seededReferenceCapGate T) x H).found.card)≤
      Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+2*((roots.length:ℝ)+(H:ℝ)*μ)/T := by
  intro μ P Q
  let out := referenceGraphReportPath (seededReferenceCountStep R roots (seededReferenceCapGate T) W) H 0
  let C (t : Path (IntegerAction W) H) := T<seededReferenceKnown roots.length W (finalHistory H [] t)
  let L := pathLaw (forestPlantedVisibleKernel roots.length W μ (by dsimp [μ]; positivity)) [] H
  have hRewrite : (fun x=>T<(seededReferenceState R roots (seededReferenceCapGate T) x H).found.card)=C∘out := by
    funext x
    unfold Function.comp C out
    rw [native_seeded_actual_count_known R roots hRoots hND T W H hW x d]
  rw [hRewrite,←reference_event_mapLaw Q out C]
  have hh := native_seeded_conditioned_prefix_to_pgw R roots hRoots hND T W H hT0 hr hT hW q hq h1 Z hZ A hA
  have hμ : 0≤μ := by dsimp [μ]; positivity
  have hB := native_pgw_known_overflow_probability roots.length W H T hT0 μ hμ
  have hA' := hh (univ.filter C)
  change |(∑ t∈univ.filter C,(mapLaw Q out).mass t)-∑ t∈univ.filter C,L.mass t|≤_ at hA'
  rw [←seeded_eventProb_filter,←seeded_eventProb_filter] at hA'
  have hM := (abs_le.mp hA').2
  change eventProb L C≤_ at hB
  change eventProb (mapLaw Q out) C-eventProb L C≤
    Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+((roots.length:ℝ)+(H:ℝ)*μ)/T at hM
  calc
    eventProb (mapLaw Q out) C ≤ eventProb L C +
        (Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+((roots.length:ℝ)+(H:ℝ)*μ)/T) := by linarith only [hM]
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith only [hB]

#print axioms native_seeded_actual_cap_overflow_probability
end
end JSP960.CriticalQuery.FixedSample

