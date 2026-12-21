module

public import CriticalQueryReverseCountLiftTV
@[expose] public section

/-! Single exact integer offspring comparison through the common
one-color Poisson law. Unlike a likelihood-ratio argument, the symmetric
Hellinger estimate does not charge absent high-count support. -/
namespace JSP960.CriticalQuery.Poissonization
open Finset FixedSample Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def uncoloredCountTag (m : ℕ) : Fin m→Option Empty := fun _=>none

theorem uncolored_count_bucket (m : ℕ) (z : Option Empty) : bucketSize (uncoloredCountTag m) z=m := by
  cases z with
  | some a => exact a.elim
  | none =>
    have h := bucketSize_sum (uncoloredCountTag m)
    rwa [Fintype.sum_option,Fintype.sum_empty,add_zero] at h

theorem physical_integer_count_hsq
    (U : Finset V) (k : ℕ) (xs : List V) (hn : xs.Nodup)
    (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (R W : ℕ) (p h : ℝ) (hp : 0<p) (hp1 : p<1) (hh : 0<h) :
    let q := ((k:ℝ)+1)/U.card
    h≤(xs.length:ℝ)*q → h≤(R:ℝ)*p →
    hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval (uncoloredCountTag xs.length) W))
      (mapLaw (iid p hp.le hp1.le R) (markedEval (uncoloredCountTag R) W)) ≤
      16*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+8*xs.length*q^2+2*R*p^2+
        ((xs.length:ℝ)*q-(R:ℝ)*p)^2/h := by
  dsimp only
  intro hq hR
  let refRates := fun _ : Option Empty=>(R:ℝ)*p
  let Q := poiColors refRates (fun _=>by dsimp [refRates]; positivity) W
  have hA := real_marked_batch_ideal U k xs hn hu hm hk (uncoloredCountTag xs.length) W refRates
    (fun _=>by dsimp [refRates]; positivity) h hh
    (by simpa only [uncolored_count_bucket] using hq) hR
  dsimp only at hA
  rw [uncolored_count_bucket,Fintype.sum_empty,add_zero] at hA
  have hB := colored_poissonization_hsq (bucketSize (uncoloredCountTag R)) p hp hp1 W
  have hB' : hsq (mapLaw (iid p hp.le hp1.le R) (markedEval (uncoloredCountTag R) W)) Q≤(R:ℝ)*p^2 := by
    rw [independent_markedEval]
    simpa only [uncolored_count_bucket,refRates,Fintype.sum_option,Fintype.sum_empty,add_zero] using hB
  apply (hsq_triangle_sq _ Q _).trans
  rw [hsq_comm_finite Q]
  dsimp only [Q,refRates] at *
  have he : 4*(((xs.length:ℝ)*(((k:ℝ)+1)/U.card)-(R:ℝ)*p)^2/(4*h))=
      (((xs.length:ℝ)*(((k:ℝ)+1)/U.card)-(R:ℝ)*p)^2/h) := by
    field_simp [hh.ne']
    ring
  linarith only [hA,hB',he]

#print axioms physical_integer_count_hsq
end
end JSP960.CriticalQuery.Poissonization
