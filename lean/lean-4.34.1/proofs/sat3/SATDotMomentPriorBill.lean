module

public import SATDotMomentPrior
public import Response.SATModel.PriorCap
@[expose] public section

/-! A block certificate for the true scalar cost V. The only rounding
is upward integer division in the weights b_n; the existing midpoint
tail handles every omitted order. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset Real Filter
open Response.ER (Law)
open Response.SATModel (moment power_budget moment_mem)
open Response.SATModel.Field (Box Row sortedRuns runs endpoints)
open Response.SATSign (orbitRows ceilDiv)

def rootUnits : ℕ → ℤ
  | 0 => 1000000000000
  | n+1 => ceilDiv ((2*(n:ℤ)+1)*rootUnits n) (2*((n:ℤ)+1))

theorem coeff_units (n : ℕ) : 1000000000000*halfCoeff n ≤ (rootUnits n:ℝ) := by
  induction n with
  | zero => norm_num [rootUnits,halfCoeff]
  | succ n ih =>
    have hI : (0:ℤ)<2*((n:ℤ)+1) := by omega
    have h := le_ceil_mul ((2*(n:ℤ)+1)*rootUnits n) hI
    have hR : (2*(n:ℝ)+1)*(rootUnits n:ℝ) ≤ (rootUnits (n+1):ℝ)*(2*((n:ℝ)+1)) := by
      rw [rootUnits]
      exact_mod_cast h
    have e := halfCoeff_step n
    have hh := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (2*(n:ℝ)+1) by positivity)
    exact le_of_mul_le_mul_right (by nlinarith only [hR,e,hh]) (by positivity : 0 < 2*((n:ℝ)+1))

theorem unit_nonneg (n : ℕ) : 0 ≤ (rootUnits n:ℝ) :=
  (mul_nonneg (by norm_num) (halfCoeff_mem n).1).trans (coeff_units n)

theorem coeff_antitone : Antitone halfCoeff := by
  apply antitone_nat_of_succ_le
  intro n
  have h := halfCoeff_step n
  have h₁ := (halfCoeff_mem n).1
  have h₂ : 0 < 2*((n:ℝ)+1) := by positivity
  apply le_of_mul_le_mul_left _ h₂
  nlinarith only [h,h₁]

def tabV (H : ℕ) : List Row → ℤ
  | [] => 0
  | r::xs => ((runs H xs-r.1:ℕ):ℤ)*rootUnits (r.1-1)*r.2.2^2 + tabV H xs

def termV (P : Law) (i : ℕ) := halfCoeff (i-1)*(moment P i)^2

theorem blockV {P : Law} (hp : P ∈ SATModel.Field.Box) {H : ℕ} {xs : List Row}
    (hr : sortedRuns H xs=true) (hs : ∀ r ∈ xs, r ∈ orbitRows) :
    (∑ i ∈ range H,termV P i) ≤ (∑ i ∈ range (runs H xs),termV P i) +
      (tabV H xs:ℝ)/10^32 := by
  induction xs with
  | nil => simp [runs,tabV]
  | cons r xs ih =>
    simp only [sortedRuns,Bool.and_eq_true,decide_eq_true_eq] at hr
    have ih' := ih hr.2 (fun s h => hs s (List.mem_cons_of_mem r h))
    have hz := (endpoints hp (hs r (List.mem_cons_self))).2
    let m := runs H xs-r.1
    let u := (r.2.2:ℝ)/10000000000
    let B := (rootUnits (r.1-1):ℝ)/1000000000000
    have hB : 0 ≤ B := div_nonneg (unit_nonneg _) (by norm_num)
    have ht : ∑ i ∈ range m, termV P (r.1+i) ≤ (m:ℝ)*B*u^2 := by
      calc
        _ ≤ ∑ _i ∈ range m, B*u^2 := by
          apply sum_le_sum
          intro i _
          unfold termV
          have hstep₀ : r.1 ≤ r.1+i := by omega
          have hstep₁ : r.1-1 ≤ r.1+i-1 := by omega
          have hu : moment P (r.1+i) ≤ u := (SATSign.moment_antitone P hstep₀).trans (by
            dsimp [u]; linarith only [hz])
          have hb : halfCoeff (r.1+i-1) ≤ B := (coeff_antitone hstep₁).trans (by
            dsimp [B]; linarith only [coeff_units (r.1-1)])
          exact mul_le_mul hb (pow_le_pow_left₀ (moment_mem _ _).1 hu 2) (sq_nonneg _) hB
        _ = _ := by simp [nsmul_eq_mul,mul_assoc]
    have he : (∑ i ∈ range (runs H xs),termV P i) =
        (∑ i ∈ range r.1,termV P i) + ∑ i ∈ range m,termV P (r.1+i) := by
      rw [← sum_range_add (termV P), Nat.add_sub_of_le hr.1]
    rw [he] at ih'
    simp only [runs,tabV,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    change _ ≤ _ + ((m:ℝ)*(rootUnits (r.1-1):ℝ)*(r.2.2:ℝ)^2+_)/_
    have ht' : ∑ i ∈ range m,termV P (r.1+i) ≤
        (m:ℝ)*(rootUnits (r.1-1):ℝ)*(r.2.2:ℝ)^2/10^32 := by
      refine ht.trans_eq ?_
      dsimp [B,u]
      ring
    linarith only [ih',ht']

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem scalar_prefix {P : Law} (hp : P ∈ SATModel.Field.Box) :
    ∑ j ∈ range 1593, halfCoeff j/2*(moment P (j+1))^2 ≤ 0.127301632 := by
  have h := blockV hp (H:=1594) (xs:=orbitRows) (by decide +kernel) (fun _ h => h)
  have hnum : tabV 1594 orbitRows ≤ 25460326199990127375539783158479 := by decide +kernel
  have hn : (tabV 1594 orbitRows:ℝ) ≤ 25460326199990127375539783158479 := by exact_mod_cast hnum
  change (∑ j ∈ range (1+1593),termV P j) ≤ (∑ j ∈ range 1,termV P j)+_ at h
  rw [sum_range_add] at h
  have he : (∑ j ∈ range 1593,halfCoeff j/2*(moment P (j+1))^2) =
      (∑ j ∈ range 1593,termV P (1+j))/2 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    unfold termV
    rw [show 1+j-1=j by omega]
    ring
  rw [he]
  norm_num at hn ⊢
  linarith only [h,hn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem scalar_tail {P : Law} (hp : P ∈ SATModel.Field.Box) (N : ℕ) :
    ∑ j ∈ range N,halfCoeff (1593+j)/2*(moment P (1593+j+1))^2 ≤ 0.000000792 := by
  obtain ⟨hs,h⟩ := true_squared_tail hp.2 1593
  have hU : (rootUnits 1593:ℝ) ≤ 14134586690 := by
    exact_mod_cast (show rootUnits 1593 ≤ 14134586690 by decide +kernel)
  have he := (endpoints hp (r:=(1593,521564,559642)) (by decide +kernel)).2
  have hM : moment P 1593 ≤ 0.0000559642 := by norm_num at he ⊢; linarith only [he]
  have hB : (∑' j,(moment P (1593+j+1))^2) ≤ 2*moment P 1593 := by
    have hs0 := sum_nonneg (s:=range 1593) (fun i _ => (moment_mem P (i+1)).1)
    calc
      _ ≤ _ := h
      _ ≤ (moment P 1593/2)*4 := mul_le_mul_of_nonneg_left (by linarith only [hs0])
        (div_nonneg (moment_mem P 1593).1 (by norm_num))
      _ = _ := by ring
  have hC : halfCoeff 1593 ≤ 0.01413458669 := by
    norm_num at hU ⊢
    linarith only [hU,coeff_units 1593]
  have hF : (∑ j ∈ range N,(moment P (1593+j+1))^2) ≤ 0.0001119284 :=
    (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (by linarith only [hB,hM])
  calc
    _ ≤ ∑ j ∈ range N, (0.01413458669/2)*(moment P (1593+j+1))^2 := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hb := (coeff_antitone (show 1593 ≤ 1593+j by omega)).trans hC
      linarith only [hb]
    _ ≤ 0.000000792 := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ) ≤ 0.01413458669/2)]

theorem scalar_price {P : Law} (hp : P ∈ SATModel.Field.Box) : priorHalf P ≤ 0.127303 := by
  let f := fun n => halfCoeff n/2*(moment P (n+1))^2
  apply le_of_tendsto (priorHalf_limit hp.2.1)
  filter_upwards [eventually_ge_atTop 1593] with n hn
  let m := n-1593
  have he : n=1593+m := (Nat.add_sub_of_le hn).symm
  change (∑ i ∈ range n,f i) ≤ 0.127303
  rw [he,sum_range_add]
  have h₁ := scalar_prefix hp
  have h₂ := scalar_tail hp m
  linarith only [h₁,h₂]

#print axioms scalar_prefix
#print axioms scalar_tail
#print axioms scalar_price
end Response.SATSign.DotMoment
