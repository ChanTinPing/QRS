module

public import CriticalQueryBoundedIidBirths
@[expose] public section

/-! Exact finite mean calibration for the truncated prescribed count:
removing a negligible count tail changes the one-step mean by at most
the range times the discarded probability. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X : Type*} [Fintype X]

theorem conditioning_mean_of_bounded_observable (P : FiniteLaw X)
    (e : X→Prop) [DecidablePred e] (he : 0<probability P e) (f : X→ℝ) (M : ℝ)
    (hf : ∀ x,0≤f x ∧ f x≤M) :
    |pathMean (conditionalEventLaw P e he) f-pathMean P f|≤
      M*probability P (fun x=>¬e x) := by
  classical
  let t := probability P e
  let u := probability P (fun x=>¬e x)
  let A := ∑ x,if e x then P.mass x*f x else 0
  let B := ∑ x,if e x then 0 else P.mass x*f x
  let m := pathMean (conditionalEventLaw P e he) f
  have ht : 0<t := he
  have hTU : t+u=1 := probability_compl_sum P e
  have hu : 0≤u := sum_nonneg (fun x _=>by
    split
    · exact P.nonneg x
    · exact le_rfl)
  have hM : 0≤m := sum_nonneg (fun x _=>mul_nonneg ((conditionalEventLaw P e he).nonneg x) (hf x).1)
  have hMM : m≤M := by
    unfold m pathMean
    exact (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hf x).2 ((conditionalEventLaw P e he).nonneg x))).trans_eq
      (by rw [←sum_mul,FiniteLaw.total,one_mul])
  have hA : A=t*m := by
    unfold A m pathMean
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : e x
    · simp only [conditionalEventLaw,hx,ite_true]
      change _=t*(P.mass x/t*f x)
      field_simp [ht.ne']
    · simp [conditionalEventLaw,hx]
  have hB : 0≤B := sum_nonneg (fun x _=>by
    by_cases hx : e x
    · simp [hx]
    · simpa [hx] using mul_nonneg (P.nonneg x) (hf x).1)
  have hBM : B≤M*u := by
    unfold B u probability
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : e x
    · simp [hx]
    · simp only [hx,ite_false,not_false_eq_true,ite_true]
      exact (mul_le_mul_of_nonneg_left (hf x).2 (P.nonneg x)).trans_eq (mul_comm _ _)
  have hSum : pathMean P f=A+B := by
    unfold pathMean A B
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _=>by by_cases hx : e x <;> simp [hx])
  change |m-pathMean P f|≤M*u
  rw [hSum,hA,show m-(t*m+B)=u*m-B by nlinarith]
  apply abs_le.mpr
  have hUM : u*m≤M*u := (mul_le_mul_of_nonneg_left hMM hu).trans_eq (mul_comm _ _)
  have hU : 0≤u*m := mul_nonneg hu hM
  constructor <;> linarith

#print axioms conditioning_mean_of_bounded_observable
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem bounded_iid_births_mean_near_raw (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (R W C : ℕ) (hW : C≤W+2) (t : ℝ) (ht : 0≤t)
    (hpos : 0<probability (iid p hp hp1 R) (fun w=>rawIidCount R w≤C)) :
    |liftedPrescribedCountMean (boundedIidBirths p hp hp1 R W C hpos)-(R:ℝ)*p|≤
      (R:ℝ)*Real.exp ((R:ℝ)*p*(Real.exp t-1)-t*C) := by
  classical
  let P := iid p hp hp1 R
  let e := fun w=>rawIidCount R w≤C
  let Q := conditionalEventLaw P e hpos
  let f := fun w : Path Bool R=>(rawIidCount R w:ℝ)
  have hM : liftedPrescribedCountMean (boundedIidBirths p hp hp1 R W C hpos)=pathMean Q f := by
    unfold liftedPrescribedCountMean boundedIidBirths
    rw [pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro w _
    by_cases hm : e w
    · congr 1
      change ((min (W+2) (∑ i : Fin R,if pathEquiv Bool R w i then 1 else 0):ℕ):ℝ)=_
      rw [←raw_iid_count_eq_coordinates,Nat.min_eq_right (hm.trans hW)]
    · have hz : Q.mass w=0 := by simp [Q,conditionalEventLaw,hm]
      change Q.mass w*_ = Q.mass w*_
      rw [hz,zero_mul,zero_mul]
  rw [hM]
  have hBounds (w : Path Bool R) : 0≤f w ∧ f w≤(R:ℝ) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le (α:=ℝ)).mpr (raw_iid_count_upper R w)⟩
  have hDiff := conditioning_mean_of_bounded_observable P e hpos f (R:ℝ) hBounds
  change |pathMean Q f-pathMean (iid p hp hp1 R) (fun w=>(rawIidCount R w:ℝ))|≤_ at hDiff
  rw [raw_iid_count_mean p hp hp1 R] at hDiff
  apply hDiff.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change probability P (fun w=>¬rawIidCount R w≤C)≤_
  simp only [not_le]
  exact raw_iid_count_tail p hp hp1 R C t ht

#print axioms bounded_iid_births_mean_near_raw
end
end JSP960.CriticalQuery.FixedSample

