module

public import CriticalQuerySupercriticalOrdinalQuery
public import CriticalQuerySupercriticalConditionedPrefixDebt
public import CriticalQuerySupercriticalFiniteBallDebt
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Poissonization
open scoped Classical
noncomputable section

private theorem native_prob_difference_three_bad {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A B C E F : X→Prop) (h : ∀ x,¬C x→¬E x→¬F x→(A x↔B x)) :
    |eventProb P A-eventProb P B|≤eventProb P C+eventProb P E+eventProb P F := by
  unfold eventProb
  rw [←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _=>?_ )
  by_cases hA : A x <;> by_cases hB : B x
  · simp only [hA,hB,ite_true,sub_self,abs_zero]
    split_ifs <;> linarith only [P.nonneg x]
  · by_cases hc : C x <;> by_cases he : E x <;> by_cases hf : F x
    all_goals try
      simp only [hA,hB,hc,he,hf,ite_true,ite_false,sub_zero,abs_of_nonneg (P.nonneg x)]
      linarith only [P.nonneg x]
    exact (hB ((h x hc he hf).mp hA)).elim
  · by_cases hc : C x <;> by_cases he : E x <;> by_cases hf : F x
    all_goals try
      simp only [hA,hB,hc,he,hf,ite_true,ite_false,zero_sub,abs_neg,abs_of_nonneg (P.nonneg x)]
      linarith only [P.nonneg x]
    exact (hA ((h x hc he hf).mpr hB)).elim
  · simp only [hA,hB,ite_false,sub_self,abs_zero]
    split_ifs <;> linarith only [P.nonneg x]

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 6000000 in
theorem native_seeded_conditioned_peel_to_pgw
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hT0 : 0<T) (hr : 0<R.card) (hT : 2*T≤R.card) (hW : R.card≤W+2)
    (hH : 0<H) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (Z : Finset (Finset V)) (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (A : (↥Z→Bool)→Prop) (hA : 0<eventProb (bitField (E:=↥Z) q hq.le h1.le) A)
    (a : V) (seed : Finset (ℕ×ℕ))
    (hSeedIdx : ∀ e∈seed,e.1<roots.length∧e.2<roots.length)
    (hSeed : ∀ x : Finset V→Bool,seededPinClause A x→
      forestPlantedMapPairs roots a (symmetrizeOrderedPairs seed)=
        seededOrderedOf (Z.filter (fun e=>x e=true)))
    (threshold depth : ℕ) :
    let μ := (R.card:ℝ)*q
    let P := bitField (E:=Finset V) q hq.le h1.le
    let Q := nativeConditionalFiniteLaw P (seededPinClause A) (by rwa [seeded_pin_probability])
    let L := pathLaw (forestPlantedVisibleKernel roots.length W μ (by positivity)) [] H
    let B := nativeOrdinalAllRootsPeel roots.length W H threshold depth seed
    |eventProb Q (fun x=>∀ u∈roots.toFinset,u∈nativeParallelPeel (referenceRosterGraph R x) threshold (depth+1))-
        eventProb L B|≤
      (roots.toFinset.card:ℝ)*(∑ j : Fin (depth+1),((Fintype.card V:ℝ)*q)^j.val)/H+(T:ℝ)^2*q+
      2*Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+3*((roots.length:ℝ)+(H:ℝ)*μ)/T := by
  intro μ P Q L B
  let g := seededReferenceCapGate (V:=V) T
  let out := referenceGraphReportPath (seededReferenceCountStep R roots g W) H 0
  let φ (x : Finset V→Bool) := ∀ u∈roots.toFinset,u∈nativeParallelPeel (referenceRosterGraph R x) threshold (depth+1)
  let ψ (x : Finset V→Bool) := B (out x)
  let C (x : Finset V→Bool) := H<(nativePeelBall (referenceRosterGraph R x) depth roots.toFinset).card
  let E (x : Finset V→Bool) := T<(seededReferenceState R roots g x H).found.card
  let F (x : Finset V→Bool) := (seededReferenceState R roots g x H).found.card≤T ∧
    ∃ e∈seededReferenceUnreadEdges R roots g H x Z,x e=true
  let φ' (x : Finset V→Bool) := seededPinClause A x∧φ x
  let ψ' (x : Finset V→Bool) := seededPinClause A x∧ψ x
  have hPoint : ∀ x,¬C x→¬E x→¬F x→(φ' x↔ψ' x) := by
    intro x hc he hf
    by_cases ha : seededPinClause A x
    · have he' : (seededReferenceState R roots g x H).found.card≤T := Nat.le_of_not_gt he
      have hf' : ∀ e∈seededReferenceUnreadEdges R roots g H x Z,x e=false := by
        intro e hE
        by_cases hb : x e=true
        · exact (hf ⟨he',e,hE,hb⟩).elim
        · simpa only [Bool.not_eq_true] using hb
      change (seededPinClause A x∧φ x)↔(seededPinClause A x∧ψ x)
      simp only [ha,true_and]
      exact native_seeded_literal_peel_event_recovers R roots hRoots hND T W H hW x a Z seed hZ hSeedIdx
        (hSeed x ha) hf' threshold depth he' (Nat.le_of_not_gt hc)
    · simp [φ',ψ',ha]
  have hForget (X : (Finset V→Bool)→Prop) :
      eventProb Q X=eventProb Q (fun x=>seededPinClause A x∧X x) := by
    rw [seeded_eventProb_filter,seeded_eventProb_filter]
    have hpin : 0<eventProb P (seededPinClause A) := by
      change 0<eventProb (bitField (E:=Finset V) q hq.le h1.le) (seededPinClause A)
      rwa [seeded_pin_probability]
    change (∑ x∈univ.filter X,(nativeConditionalFiniteLaw P (seededPinClause A) hpin).mass x)=
      ∑ x∈univ.filter (fun x=>seededPinClause A x∧X x),(nativeConditionalFiniteLaw P (seededPinClause A) hpin).mass x
    rw [nativeConditionalFiniteLaw_event,nativeConditionalFiniteLaw_event]
    congr 1
    apply congrArg (eventProb P)
    funext x
    simp only [mem_filter,mem_univ,true_and]
    exact propext (by tauto)
  have hSame := native_prob_difference_three_bad Q φ' ψ' C E F hPoint
  change |eventProb Q (fun x=>seededPinClause A x∧φ x)-
    eventProb Q (fun x=>seededPinClause A x∧ψ x)|≤_ at hSame
  rw [←hForget φ,←hForget ψ] at hSame
  have hV (K : FiniteLaw (Path (IntegerAction W) H)) :
      (∑ x∈univ.filter B,K.mass x)=eventProb K B := (seeded_eventProb_filter K B).symm
  have hCmp := (native_seeded_conditioned_prefix_to_pgw R roots hRoots hND T W H hT0 hr hT hW
    q hq h1 Z (fun e he=>(hZ e he).2) A hA) (univ.filter B)
  change |(∑ x∈univ.filter B,(mapLaw Q out).mass x)-∑ x∈univ.filter B,L.mass x|≤_ at hCmp
  rw [hV,hV,reference_event_mapLaw] at hCmp
  have hC := native_reference_conditioned_ball_tail R roots.toFinset Z (fun e he=>(hZ e he).2)
    q hq.le h1.le A hA depth H hH
  have hE := native_seeded_actual_cap_overflow_probability R roots hRoots hND T W H hT0 hr hT hW
    q hq h1 Z (fun e he=>(hZ e he).2) A hA a
  have hF := seeded_reference_unread_extra_given_pins R roots g H T Z A q hq.le h1.le hA
  dsimp only at hC hE hF
  change eventProb Q C≤_ at hC
  change eventProb Q E≤
    Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+2*((roots.length:ℝ)+(H:ℝ)*μ)/T at hE
  change eventProb Q F≤_ at hF
  change |eventProb Q ψ-eventProb L B|≤
    Real.sqrt ((H:ℝ)*seededReferenceOneDebt R.card T q μ)+((roots.length:ℝ)+(H:ℝ)*μ)/T at hCmp
  change |eventProb Q φ-eventProb L B|≤_
  refine (abs_sub_le _ (eventProb Q ψ) _).trans ((add_le_add hSame hCmp).trans ?_)
  have hLeft := add_le_add (add_le_add hC hE) hF
  refine (add_le_add_left hLeft _).trans_eq ?_
  ring

#print axioms native_seeded_conditioned_peel_to_pgw
end
end JSP960.CriticalQuery.FixedSample

