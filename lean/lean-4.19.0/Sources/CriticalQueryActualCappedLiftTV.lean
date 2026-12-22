module

public import CriticalQueryBoundedIidMean
public import CriticalQueryOrderedIntegerDecode
@[expose] public section

/-! The concrete capped ER reference for the real ordered FIFO. A
zero-bit row always survives the cap; no normalizing probability is
assumed. Its path-TV bill stays on the capped reference lift. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def zeroBitTape : (n : ℕ)→Path Bool n
  | 0 => PUnit.unit
  | n+1 => (false,zeroBitTape n)

theorem zeroBitTape_has_zero_count (n : ℕ) : rawIidCount n (zeroBitTape n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rawIidCount,zeroBitTape,ih]

theorem bounded_iid_event_positive (p : ℝ) (hp : 0<p) (hp1 : p<1) (R C : ℕ) :
    0<probability (iid p hp.le hp1.le R) (fun w=>rawIidCount R w≤C) := by
  classical
  let P := iid p hp.le hp1.le R
  have hZ : 0<P.mass (zeroBitTape R) :=
    positive_pathLaw _ (fun _=>bern_pos p hp hp1) [] R (zeroBitTape R)
  have hE : rawIidCount R (zeroBitTape R)≤C := by simp [zeroBitTape_has_zero_count]
  unfold probability
  apply hZ.trans_le
  have H := single_le_sum (s:=(univ : Finset (Path Bool R)))
    (f:=fun w=>if rawIidCount R w≤C then P.mass w else 0)
    (fun w _=>by
      by_cases h : rawIidCount R w≤C
      · simpa only [ite_eq_left h] using P.nonneg w
      · simp [h]) (mem_univ (zeroBitTape R))
  simp only [ite_eq_left hE] at H
  convert H using 1
  apply sum_congr rfl
  intro w _
  by_cases wh : rawIidCount R w≤C <;> simp [wh,P]

def cappedIntegerReference {W : ℕ} (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (C : ℕ) (remaining : List (IntegerAction W)→Option ℕ)
    (h : List (IntegerAction W)) : FiniteLaw (IntegerAction W) :=
  match remaining h with
  | none => mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
  | some R => boundedIidBirths p hp.le hp1.le R W C (bounded_iid_event_positive p hp hp1 R C)

def cappedIntegerRowBill (G : SimpleGraph V) [DecidableRel G.Adj] (W C : ℕ)
    (p a t : ℝ) (ref : Option ℕ) (act : ArrivalAction V) : ℝ :=
  match ref with
  | none => pairIntegerAllowance G W p a ref act
  | some R => 2*pairIntegerAllowance G W p a ref act+
      4*Real.exp ((R:ℝ)*p*(Real.exp t-1)-t*C)

theorem actual_ordered_capped_lift_step_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W C : ℕ) (p a t : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a) (ht : 0≤t)
    (remaining : List (IntegerAction W)→Option ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) :
    let L := cappedIntegerReference p hp hp1 C remaining
    hsq (orderedTrueKernel G T W h) (orderedLiftKernel G T W L h)≤
      cappedIntegerRowBill G W C p a t (remaining (h.map Prod.fst))
        (canonicalArrival (orderedFineCursor G T W h)) := by
  dsimp only
  have H := ordered_lift_local_hsq_bound G T W p a hp hp1 ha remaining h
  cases he : remaining (h.map Prod.fst) with
  | none =>
    simpa only [orderedLiftKernel,referenceIntegerKernel,cappedIntegerReference,cappedIntegerRowBill,he] using H
  | some R =>
    simp only [orderedTrueKernel,orderedLiftKernel,cappedIntegerReference,cappedIntegerRowBill,he]
    exact bounded_iid_births_true_row_hsq G W R C p a t hp hp1 ha ht _ _

theorem actual_ordered_capped_lift_fine_tv_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W C n : ℕ) (p a t : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a) (ht : 0≤t)
    (remaining : List (IntegerAction W)→Option ℕ) (e : ℝ) (he : 0≤e) :
    let L := cappedIntegerReference p hp hp1 C remaining
    let B := fun h : List (IntegerAction W×OrderedArrival W V) =>
      cappedIntegerRowBill G W C p a t (remaining (h.map Prod.fst))
        (canonicalArrival (orderedFineCursor G T W h))
    EventTVBound (pathLaw (orderedLiftKernel G T W L) [] n).mass
      (pathLaw (orderedTrueKernel G T W) [] n).mass
      (probability (pathLaw (orderedLiftKernel G T W L) [] n)
        (fun w=>e<costSum B (finalHistory n [] w))+√e) := by
  dsimp only
  exact tv_from_reverse_path_upper_bill _ _ _
    (actual_ordered_capped_lift_step_bound G T W C p a t hp hp1 ha ht remaining) n e he

#print axioms actual_ordered_capped_lift_fine_tv_bound
end
end JSP960.CriticalQuery.FixedSample

