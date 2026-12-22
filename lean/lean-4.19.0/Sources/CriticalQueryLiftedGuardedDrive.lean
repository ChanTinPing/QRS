module

public import CriticalQueryLiftedPhysicalMGF
public import CriticalQueryLiftedDriftError
@[expose] public section

/-! Simultaneous signed prefix score estimates in the actual lifted
filtration. The martingale center is the prescribed-count mean divided
by the genuine fresh physical row size, never the true hypergeometric
sampling fraction. A predictable feasibility guard permits stopping. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def liftedBatchGood (G : SimpleGraph V) [DecidableRel G.Adj] (W C : ℕ)
    (act : ArrivalAction V) (Q : FiniteLaw (IntegerAction W)) : Prop :=
  match act with
  | .pop x U k _ =>
    let B := hostHits G x U
    B.card≤W+2 ∧ ∀ a,0<Q.mass a→countFits B U k a ∧ eventTagCount a≤C
  | _ => True

def liftedCenteredPhysicalScore (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (f : V→ℝ) (act : ArrivalAction V) (Q : FiniteLaw (IntegerAction W)) (z : Arrival (V:=V)) : ℝ :=
  match act with
  | .pop x U _ _ =>
    let B := hostHits G x U
    scoreSum f (retainedPayload z)-(liftedPrescribedCountMean Q/B.card)*scoreSum f B
  | _ => 0

theorem lifted_action_mgf (G : SimpleGraph V) [DecidableRel G.Adj] (W C : ℕ)
    (f : V→ℝ) (act : ArrivalAction V) (Q : FiniteLaw (IntegerAction W))
    (b θ : ℝ) (hb : 0≤b) (hf : ∀ x,|f x|≤b)
    (hθ : |θ| * (2*((C:ℝ)*b))≤1) (hGood : liftedBatchGood G W C act Q) :
    pathMean (outputLift (integerTaggedArrivalLaw G W act) Q none)
      (fun z=>Real.exp (θ*liftedCenteredPhysicalScore G W f act Q z.2))≤
      Real.exp (4*θ^2*((C:ℝ)*b)^2) := by
  cases act with
  | pop x U k hk =>
    exact lifted_physical_pop_signed_mgf G W x U k hk Q f b θ C hb hf hGood.1 hGood.2 hθ
  | inactive | root =>
    simp [liftedCenteredPhysicalScore,pathMean,FiniteLaw.total]
    positivity

def liftedGuardedPhysicalScore (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (f : V→ℝ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×Arrival (V:=V))→Prop)
    [DecidablePred good]
    (h : List (IntegerAction W×Arrival (V:=V))) (z : IntegerAction W×Arrival (V:=V)) : ℝ :=
  if good h then liftedCenteredPhysicalScore G W f
      (canonicalSchedule G T (h.map Prod.snd)) (L (h.map Prod.fst)) z.2
  else 0

theorem lifted_guarded_score_mgf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W C : ℕ) (f : V→ℝ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×Arrival (V:=V))→Prop) [DecidablePred good]
    (b θ : ℝ) (hb : 0≤b) (hf : ∀ x,|f x|≤b)
    (hθ : |θ| * (2*((C:ℝ)*b))≤1)
    (hA : ∀ h,good h→liftedBatchGood G W C (canonicalSchedule G T (h.map Prod.snd)) (L (h.map Prod.fst)))
    (h : List (IntegerAction W×Arrival (V:=V))) :
    pathMean (liftPath (canonicalIntegerKernel G T W) L none h)
      (fun z=>Real.exp (θ*liftedGuardedPhysicalScore G T W f L good h z))≤
      Real.exp (4*θ^2*((C:ℝ)*b)^2) := by
  by_cases hg : good h
  · simpa only [liftedGuardedPhysicalScore,ite_eq_left hg] using!
      lifted_action_mgf G W C f _ _ b θ hb hf hθ (hA h hg)
  · simp [liftedGuardedPhysicalScore,hg,pathMean,FiniteLaw.total]
    positivity

theorem simultaneous_lifted_signed_drive (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W C : ℕ) (f : I→V→ℝ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (good : List (IntegerAction W×Arrival (V:=V))→Prop) [DecidablePred good]
    (check : I→ℕ→Bool) (b R ℓ : ℝ) (hb : 0<b) (hC : 0<C)
    (hR : 0<R) (hℓ : 0≤ℓ) (hℓR : ℓ≤R) (n j : ℕ)
    (h : List (IntegerAction W×Arrival (V:=V)))
    (hcnt : ∀ i,(selectedCount (check i) n j:ℝ)≤R)
    (hf : ∀ i x,|f i x|≤b)
    (hA : ∀ t,good t→liftedBatchGood G W C (canonicalSchedule G T (t.map Prod.snd)) (L (t.map Prod.fst))) :
    eventMass (pathLaw (liftPath (canonicalIntegerKernel G T W) L none) h n)
      (fun w=>∃ i,intervalThreshold ((C:ℝ)*b) 1 R ℓ≤
        score (liftedGuardedPhysicalScore G T W (f i) L good) (check i) n j h w)
      ≤(Fintype.card I:ℝ)*Real.exp (-ℓ) := by
  have hCb : 0<(C:ℝ)*b := mul_pos (by exact_mod_cast hC) hb
  apply simultaneous_fifo_interval_control _ _ _ _ _ _ _ hCb (by norm_num) hR hℓ
    (by simpa only [one_mul] using hℓR) n j h hcnt
  intro i θ hθ t
  simpa only [mul_one] using lifted_guarded_score_mgf G T W C (f i) L good b θ hb.le (hf i) hθ hA t

#print axioms simultaneous_lifted_signed_drive
end
end JSP960.CriticalQuery.FixedSample

