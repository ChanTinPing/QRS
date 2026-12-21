module

public import Response.ERLower.PairRecodingLimit
public import Response.ER.DegreeLaw
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! Unsigned occupancy in the ordinary endpoint law. The only finite
change of measure is moving a slot from "any other name" to one name. -/
open Finset Real Filter Equiv Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph

def hitLaw (n : ℕ) [NeZero n] : Probe.Law Bool where
  w b := if b then 1/(n:ℝ) else 1-1/(n:ℝ)
  nonneg b := by
    have hn : (0:ℝ)<n := by exact_mod_cast (NeZero.pos n)
    have hN : (1:ℝ)≤n := by exact_mod_cast (NeZero.pos n)
    cases b
    · exact sub_nonneg.mpr ((div_le_one hn).mpr hN)
    · exact div_nonneg zero_le_one hn.le
  total := by rw [Fintype.sum_bool]; simp

private theorem iidUniform {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] :
    uniform (I → X)=iid (uniform X) I := by
  apply law_ext
  intro f
  simp [avg,Probe.uniform,iid]

private theorem iidProd {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (p : Probe.Law X) (f : I → X → ℝ) :
    avg (iid p I) (fun x => ∏ i, f i (x i)) = ∏ i, avg p (f i) := by
  simp only [iid,avg,Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem iidPush {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (p : Probe.Law X) (g : X → Y) :
    push (iid p I) (fun x => g ∘ x) = iid (push p g) I := by
  apply law_ext
  intro f
  unfold avg
  apply sum_congr rfl
  intro y _
  congr 1
  have eq (x : I → X) : (atom (g ∘ x)).w y = ∏ i, (atom (g (x i))).w (y i) := by
    simp [atom,prod_boole,funext_iff]
  change avg (iid p I) (fun x => (atom (g ∘ x)).w y) = _
  simp_rw [eq]
  exact iidProd p (fun i x => (atom (g x)).w (y i))

private def hitBit {n : ℕ} (x y : Fin n) : Bool := decide (x=y)

private theorem hit_push {n : ℕ} [NeZero n] (x : Fin n) :
    push (uniform (Fin n)) (hitBit x)=hitLaw n := by
  let q := push (uniform (Fin n)) (hitBit x)
  have h : q.w true=1/(n:ℝ) := by
    simp [q,push,SATGraph.mix,avg,Probe.uniform,atom,hitBit,one_div]
  have H := q.total
  rw [Fintype.sum_bool,h] at H
  have he : q.w = (hitLaw n).w := by
    funext b
    cases b
    · change q.w false=1-1/(n:ℝ)
      linarith
    · exact h
  apply law_ext
  intro f
  change avg q f=_
  simp [avg,he]

def bitCensus (t j : ℕ) (b : Bool) := if b then j else t-j

def hitMass (n m j : ℕ) [NeZero n] :=
  Profile.mass (Slots m) (hitLaw n) (bitCensus (2*m) j)

private theorem hit_count_iff {n m : ℕ} (v : PairWord (Fin n) m) (x : Fin n) (j : ℕ) :
    histogram (hitBit x ∘ v)=bitCensus (2*m) j ↔ pairDegree v x=j := by
  have ht : histogram (hitBit x ∘ v) true=pairDegree v x := by
    simp [Profile.hist_sum,hitBit,pairDegree,eq_comm]
  constructor
  · intro h
    exact ht.symm.trans (congrFun h true)
  · intro H
    funext b
    cases b
    · have K := Profile.total (hitBit x ∘ v)
      rw [Fintype.sum_bool,ht,H] at K
      simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at K
      simp only [bitCensus,Bool.false_eq_true,ite_false]
      omega
    · exact ht.trans H

theorem frequency_mean {n m : ℕ} [NeZero n] (j : ℕ) :
    avg (uniform (PairWord (Fin n) m)) (fun v => pairFrequency v j) = hitMass n m j := by
  have he (x : Fin n) :
      avg (uniform (PairWord (Fin n) m)) (fun v => if pairDegree v x=j then 1 else 0) =
        hitMass n m j := by
    unfold hitMass Profile.mass
    rw [← hit_push x,← iidPush,avg_push,← iidUniform]
    simp only [hit_count_iff]
  unfold pairFrequency
  simp only [div_eq_mul_inv,Probe.scale_right,Profile.hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,Probe.avg_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n:ℝ)≠0 := by exact_mod_cast (NeZero.ne n)
  field_simp

private theorem hitMass_zero (n m : ℕ) [NeZero n] :
    hitMass n m 0 = (1-1/(n:ℝ))^(2*m) := by
  have hc : Fintype.card (Slots m)=2*m := by simp [Slots,Nat.mul_comm]
  have hz (v : Slots m → Bool) :
      histogram v=bitCensus (2*m) 0 ↔ ∀ i,v i=false := by
    constructor
    · intro h i
      have H := congrFun h false
      have E : (univ.filter fun i => v i=false)=univ := by
        apply eq_of_subset_of_card_le (filter_subset _ _)
        rw [card_univ,hc]
        simpa [histogram,Fintype.card_subtype,bitCensus] using H.ge
      exact (mem_filter.mp (show i∈univ.filter (fun j => v j=false) by rw [E];exact mem_univ _)).2
    · intro h
      funext b
      cases b <;> simp [Profile.hist_sum,bitCensus,h,hc]
  have he (v : Slots m → Bool) :
      (if histogram v=bitCensus (2*m) 0 then (1:ℝ) else 0)=
      ∏ i,if v i=false then (1:ℝ) else 0 := by simp [hz,prod_boole]
  unfold hitMass Profile.mass
  simp_rw [he]
  rw [iidProd (hitLaw n) (fun (_ : Slots m) b=>if b=false then (1:ℝ) else 0)]
  simp [avg,hitLaw,hc]

private theorem hitMass_step {n m j : ℕ} [NeZero n] (h : j<2*m) :
    hitMass n m (j+1)*((j:ℝ)+1)*(1-1/(n:ℝ)) =
      hitMass n m j*(↑(2*m-j):ℝ)*(1/(n:ℝ)) := by
  have H (b : Bool) : bitCensus (2*m) j b+(if true=b then 1 else 0) =
      bitCensus (2*m) (j+1) b+(if false=b then 1 else 0) := by
    cases b
    · simp [bitCensus]; omega
    · simp [bitCensus]
  simpa [hitMass,bitCensus,hitLaw] using Profile.tilt (I := Slots m) (hitLaw n) H

private theorem zero_bounds {n m : ℕ} (hn : 1<(n:ℝ)) :
    exp (-(2*(m:ℝ)/n) / (1-1/(n:ℝ))) ≤ (1-1/(n:ℝ))^(2*m) ∧
    (1-1/(n:ℝ))^(2*m)≤ exp (-(2*(m:ℝ)/n)) := by
  have h : (0:ℝ)<n := by linarith
  let x := 1-1/(n:ℝ)
  have hx : 0<x := sub_pos.mpr ((div_lt_one h).mpr hn)
  have hb : -(1/(n:ℝ))/x≤log x := by
    have H := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at H
    have E : x⁻¹-1=(1/(n:ℝ))/x := by
      rw [inv_eq_one_div,div_sub_one hx.ne']
      simp [x]
    rw [E] at H
    rw [neg_div]
    linarith
  have hu : log x≤ -(1/(n:ℝ)) := by simpa [x] using log_le_sub_one_of_pos hx
  have he : x^(2*m)=exp ((↑(2*m):ℝ)*log x) := by rw [← log_pow,exp_log (pow_pos hx _)]
  change exp _≤x^(2*m) ∧ x^(2*m)≤exp _
  rw [he,exp_le_exp,exp_le_exp]
  push_cast
  constructor
  · convert mul_le_mul_of_nonneg_left hb (show 0≤2*(m:ℝ) by positivity) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hu (show 0≤2*(m:ℝ) by positivity) using 1
    ring

variable {N M : ℕ → ℕ} {d : ℝ}

theorem occupancy_mean_limit [∀ i,NeZero (N i)] (hd : 0<d)
    (hN : Tendsto N atTop atTop) (hM : Tendsto (fun i => 2*(M i:ℝ)/N i) atTop (𝓝 d)) (j : ℕ) :
    Tendsto (fun i => hitMass (N i) (M i) j) atTop (𝓝 (poissonMass d j)) := by
  have h : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hx := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at hx
  induction j with
  | zero =>
    simp only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,hitMass_zero]
    have hl := Real.continuous_exp.continuousAt.tendsto.comp (hM.neg.div hx one_ne_zero)
    rw [div_one] at hl
    have hb := (h.eventually (eventually_gt_atTop 1)).mono fun i hi =>
      zero_bounds (m := M i) hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
      (Real.continuous_exp.continuousAt.tendsto.comp hM.neg)
      (hb.mono fun _ hi => hi.1) (hb.mono fun _ hi => hi.2)
  | succ j ih =>
    have hv := hM.sub ((tendsto_const_nhds (x := (j:ℝ))).div_atTop h)
    rw [sub_zero] at hv
    let c := (j:ℝ)+1
    have hc : 0<c := by unfold c; positivity
    have he := (ih.mul hv).div ((tendsto_const_nhds (x:=c)).mul hx) (ne_of_gt (mul_pos hc zero_lt_one))
    rw [show poissonMass d j*d/(c*1)=poissonMass d (j+1) by
      rw [div_eq_iff (by positivity)]
      unfold c
      rw [mul_comm (poissonMass d j),mul_one]
      exact (poisson_shift d j).symm] at he
    apply he.congr'
    filter_upwards [hv.eventually (lt_mem_nhds hd),h.eventually (eventually_gt_atTop 1)] with i hi hn
    have hn' : 0<(N i:ℝ) := by linarith
    have hk : j<2*M i := by
      change 0<2*(M i:ℝ)/N i-j/(N i:ℝ) at hi
      field_simp at hi
      exact_mod_cast (show (j:ℝ)<2*M i by linarith)
    have hh := hitMass_step (n := N i) hk
    rw [Nat.cast_sub hk.le,Nat.cast_mul,Nat.cast_ofNat] at hh
    change hitMass (N i) (M i) j * (2*(M i:ℝ)/N i-j/(N i:ℝ)) /
      (c*(1-1/(N i:ℝ))) = _
    have ht : 0<1-1/(N i:ℝ) := sub_pos.mpr ((div_lt_one hn').mpr hn)
    rw [div_eq_iff (mul_pos hc ht).ne']
    unfold c
    field_simp at hh ⊢
    linarith

end Response.ERLower

#print axioms Response.ERLower.frequency_mean
#print axioms Response.ERLower.occupancy_mean_limit
