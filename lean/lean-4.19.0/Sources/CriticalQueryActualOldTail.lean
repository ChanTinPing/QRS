module

public import CriticalQueryOldCubicArrivals
@[expose] public section

/-!
# Quantitative true old-history squared-rate tail
For one global exact adaptive law the conditional arrival third moment
is at most (K a)^3/6 per hidden center. This is used separately from
the active rate's linear near-time triple theorem.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_old_square_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : V→List (Arrival (V:=V))→Prop) [∀ w,DecidablePred (good w)]
    (B a : ℝ) (hB : 0≤B) (ha : 0≤a)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hRate : ∀ w∈P, ∀ hs,good w hs→ActionBudget G w B a (schedule hs))
    (K M : ℕ) (hs : List (Arrival (V:=V))) (x0 : V)
    (Q b : ℝ) (hb : 0<b)
    (ok : Path (Arrival (V:=V)) K→Prop) (err : Path (Arrival (V:=V)) K→ℝ)
    (hreal : ∀ tr,ok tr → ∃ (S : Finset V) (C : TrueChronology G P S K) (q : ℕ→ℝ),
       S⊆P ∧ (∀ w∈P,hitsNat G S w≤M) ∧
       (∀ i∈C.popIndices,0≤q i ∧ q i≤Q) ∧
       (∀ i : Fin K,(pathReadAt K hs tr i).2=fifoArrival (C.obs i.val)) ∧
       (∀ w∈P,w∉(C.state K).processed→∀ i : Fin K,good w (pathReadAt K hs tr i).1) ∧
       err tr≤∑ i∈C.popIndices,(q i*(C.oldCount x0 i:ℝ))^2) :
    probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>b<err tr) ≤
      probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>¬ok tr)+
        (Q^2*((K:ℝ)*B)*((K:ℝ)*(M.choose 3:ℝ)+(P.card:ℝ)*expCoeff ((K:ℝ)*a) 3))/b := by
  classical
  let p := pathLaw (fun h=>arrivalLaw G (schedule h)) hs K
  let before := fun (w : V) (tr : Path (Arrival (V:=V)) K) =>
    countArrivals (stoppedArrivals G w (good w)) K hs tr
  let F := fun (tr : Path (Arrival (V:=V)) K) => ∑ w∈P,(before w tr |>.choose 3:ℝ)
  let S0 : ℝ := (K:ℝ)*(M.choose 3:ℝ)
  let c : ℝ := Q^2*((K:ℝ)*B)
  let f := fun tr => c*(S0+F tr)
  have hc : 0≤c := by dsimp [c]; positivity
  have hf : ∀ tr,0≤f tr := fun tr=>mul_nonneg hc (by
    apply add_nonneg
    · dsimp [S0]; positivity
    · exact sum_nonneg fun _ _=>by positivity)
  have hEx : pathMean p F≤(P.card:ℝ)*expCoeff ((K:ℝ)*a) 3 := by
    unfold pathMean F
    simp only [mul_sum]
    rw [sum_comm]
    have hM := sum_le_sum (s:=P) fun w hw =>
      true_arrival_third_moment G w schedule (good w) B a hB ha (hRate w hw) K hs
    simpa only [p,pathMean,sum_const,nsmul_eq_mul,before] using hM
  have hEf : pathMean p f≤c*(S0+(P.card:ℝ)*expCoeff ((K:ℝ)*a) 3) := by
    have he : pathMean p f=c*(S0+pathMean p F) := by
      unfold pathMean f
      simp_rw [mul_add]
      rw [sum_add_distrib,←sum_mul,p.total,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _=>by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hEx _) hc
  have hPath (tr) (htr : ok tr) : err tr≤f tr := by
    obtain ⟨S,C,q,hS,hM,hQ,hO,hG,hE⟩ := hreal tr htr
    have hW (w : V) (hw : w∈P) (hD : w∉(C.state K).processed) :
        (hostHits G w (knownRetained (C.state K))).card≤before w tr := by
      rw [C.known_neighbor_births G hS w]
      unfold before
      rw [countArrivals_eq_sum]
      refine le_of_eq (sum_congr rfl (fun j _=>?_))
      exact (trace_birth_count G w K hs tr (good w) j (C.obs j.val) (hO j) (hG w hw hD j)).symm
    have ht := C.cubic_tally_with_guard G hS M hM (fun w=>before w tr) hW
    exact hE.trans ((C.actual_quadratic_history_bill hS x0 B Q hCode hB q hQ).trans
      (mul_le_mul_of_nonneg_left ht hc))
  change probability p (fun tr=>b<err tr)≤_
  apply (probability_mono p _ (fun tr=> (¬ok tr) ∨ (ok tr∧b<err tr)) _).trans
  · apply (probability_union_le p _ _).trans
    apply add_le_add_right
    apply (finite_predictable_markov p _ f b hb hf _).trans
    · exact div_le_div_of_nonneg_right hEf hb.le
    · intro tr htr
      exact htr.2.le.trans (hPath tr htr.1)
  · intro tr htr
    by_cases h : ok tr
    · exact Or.inr ⟨h,htr⟩
    · exact Or.inl h

#print axioms actual_old_square_tail
end
end JSP960.CriticalQuery.FixedSample
