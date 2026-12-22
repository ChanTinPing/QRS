module

public import CriticalQueryOrderedLiftPathTV
public import CriticalQueryLiftedGuardedDrive
@[expose] public section

/-! The previously checked signed-score concentration applies to the
actual randomly ordered lift: erasing only the current row's order
gives the physical shared conditional law, after any ordered history. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem ordered_prescribed_pop_has_erased_mark_free_expectation
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (Q : FiniteLaw (IntegerAction W)) (g : IntegerAction W×Arrival (V:=V)→ℝ)
    (hCap : (hostHits G x U).card≤W+2)
    (hQ : ∀ a,0<Q.mass a →countFits (hostHits G x U) U k a) :
    pathMean (orderedPrescribedStep G W (.pop x U k hk) Q)
      (fun z=>g (z.1,eraseOrderArrival z.2)) =
      pathMean (outputLift (integerTaggedArrivalLaw G W (.pop x U k hk)) Q none) g := by
  rw [orderedPrescribedStep,outputLift,pathMean_join_exact,pathMean_join_exact]
  apply sum_congr rfl
  intro a _
  by_cases h : 0<Q.mass a
  · obtain ⟨m,rfl,hmB,hmk,hR⟩:=hQ a h
    congr 1
    rw [←ordered_physical_erase_update_pop G W x U k hk m hCap hmB hmk hR,pathMean_mapLaw]
    rfl
  · have hz : Q.mass a=0 := le_antisymm (le_of_not_gt h) (Q.nonneg a)
    simp [hz]

def orderedGuardedPhysicalScore (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (f : V→ℝ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×OrderedArrival W V)→Prop) [DecidablePred good]
    (h : List (IntegerAction W×OrderedArrival W V)) (z : IntegerAction W×OrderedArrival W V) : ℝ :=
  if good h then liftedCenteredPhysicalScore G W f
    (canonicalArrival (orderedFineCursor G T W h)) (L (h.map Prod.fst)) (eraseOrderArrival z.2)
  else 0

theorem ordered_prescribed_action_mgf (G : SimpleGraph V) [DecidableRel G.Adj]
    (W C : ℕ) (f : V→ℝ) (act : ArrivalAction V) (Q : FiniteLaw (IntegerAction W))
    (b θ : ℝ) (hb : 0≤b) (hf : ∀ x,|f x|≤b) (hθ : |θ| * (2*((C:ℝ)*b))≤1)
    (hGood : liftedBatchGood G W C act Q) :
    pathMean (orderedPrescribedStep G W act Q)
      (fun z=>Real.exp (θ*liftedCenteredPhysicalScore G W f act Q (eraseOrderArrival z.2)))≤
      Real.exp (4*θ^2*((C:ℝ)*b)^2) := by
  cases act with
  | pop x U k hk =>
    rw [ordered_prescribed_pop_has_erased_mark_free_expectation G W x U k hk Q
      (fun z=>Real.exp (θ*liftedCenteredPhysicalScore G W f (.pop x U k hk) Q z.2))
      hGood.1 (fun a ha=>(hGood.2 a ha).1)]
    exact lifted_action_mgf G W C f _ Q b θ hb hf hθ hGood
  | inactive | root => simp [liftedCenteredPhysicalScore,pathMean,FiniteLaw.total]; positivity

theorem simultaneous_ordered_lift_signed_drive (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W C : ℕ) (f : I→V→ℝ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×OrderedArrival W V)→Prop) [DecidablePred good]
    (check : I→ℕ→Bool) (b R ℓ : ℝ) (hb : 0<b) (hC : 0<C)
    (hR : 0<R) (hℓ : 0≤ℓ) (hℓR : ℓ≤R) (n j : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hcnt : ∀ i,(selectedCount (check i) n j:ℝ)≤R) (hf : ∀ i x,|f i x|≤b)
    (hA : ∀ t,good t→liftedBatchGood G W C (canonicalArrival (orderedFineCursor G T W t)) (L (t.map Prod.fst))) :
    eventMass (pathLaw (orderedLiftKernel G T W L) h n)
      (fun w=>∃ i,intervalThreshold ((C:ℝ)*b) 1 R ℓ≤
        score (orderedGuardedPhysicalScore G T W (f i) L good) (check i) n j h w)
      ≤(Fintype.card I:ℝ)*Real.exp (-ℓ) := by
  have hCb : 0<(C:ℝ)*b := mul_pos (by exact_mod_cast hC) hb
  apply simultaneous_fifo_interval_control _ _ _ _ _ _ _ hCb (by norm_num) hR hℓ
    (by simpa only [one_mul] using hℓR) n j h hcnt
  intro i θ hθ t
  by_cases ht : good t
  · simpa only [orderedGuardedPhysicalScore,ite_eq_left ht,mul_one,orderedLiftKernel] using
      ordered_prescribed_action_mgf G W C (f i) _ _ b θ hb.le (hf i) hθ (hA t ht)
  · simp [orderedGuardedPhysicalScore,ht,pathMean,FiniteLaw.total]
    positivity

#print axioms simultaneous_ordered_lift_signed_drive
end
end JSP960.CriticalQuery.FixedSample

