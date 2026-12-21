module

public import CriticalQueryLiftedPhysicalFiber
public import CriticalQueryCanonicalScheduleMGF
@[expose] public section

/-! Signed drift in the lifted, not true, filtration. First prove the
physical score mean under the conditional row and then center using the
mean of the prescribed count law. The count cap makes all mgfs uniform;
its logarithmic loss is harmless for a polynomial late exploration. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def scoreSum (f : V→ℝ) (S : Finset V) : ℝ := ∑ v∈S,f v

omit [Fintype V] [DecidableEq V] in
theorem score_sum_abs (f : V→ℝ) (b : ℝ) (h : ∀ v, |f v|≤b) (S : Finset V) :
    |scoreSum f S| ≤ (S.card:ℝ)*b := by
  unfold scoreSum
  exact (abs_sum_le_sum_abs f S).trans (by simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (fun v (_ : v∈S)=>h v)))

theorem uniform_physical_score_mean (f : V→ℝ) (B : Finset V) (m : ℕ) (h : m≤B.card) :
    pathMean (retainedSliceLaw B m h) (scoreSum f)=((m:ℝ)/B.card)*scoreSum f B := by
  rw [pathMean_sliceLaw]
  have he : sliceMean B m (scoreSum f)=
      sliceMean B m (fun S=>∑ v∈B,f v*indicator S v) := by
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro S hS
    have hSB := (mem_powersetCard.mp hS).1
    unfold scoreSum indicator
    simp only [mul_ite,mul_one,mul_zero,←sum_filter]
    congr 1
    ext v
    simp only [mem_filter]
    exact ⟨fun h=>⟨hSB h,h⟩,And.right⟩
  rw [he,sliceMean_sum]
  simp only [sliceMean_smul]
  rw [scoreSum,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [one_label B m v hv h]
  ring

def eventTagCount {W : ℕ} (a : IntegerAction W) : ℕ := a.elim 0 Fin.val

def countFits (B U : Finset V) (k : ℕ) {W : ℕ} (a : IntegerAction W) : Prop :=
  ∃ m : Fin (W+3), a=some m ∧ m.val≤B.card ∧ m.val≤k ∧ k-m.val≤(U\B).card

def liftedPrescribedCountMean {W : ℕ} (Q : FiniteLaw (IntegerAction W)) : ℝ :=
  pathMean Q (fun a=>(eventTagCount a:ℝ))

/-- Exact outgoing score at a physical pop under a prescribed count-law.
The support hypothesis prevents falling into the null-fiber sentinel. -/
theorem lifted_physical_pop_score_mean
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : ℕ) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (Q : FiniteLaw (IntegerAction W)) (f : V→ℝ)
    (hCap : (hostHits G x U).card≤W+2)
    (hQ : ∀ a, 0<Q.mass a →countFits (hostHits G x U) U k a) :
    let B := hostHits G x U
    pathMean (outputLift (integerTaggedArrivalLaw G W (.pop x U k hk)) Q none)
      (fun z=>scoreSum f (retainedPayload z.2)) =
      (liftedPrescribedCountMean Q/B.card)*scoreSum f B := by
  dsimp only
  rw [outputLift,pathMean_join_exact]
  unfold liftedPrescribedCountMean pathMean
  let B := hostHits G x U
  have he (a : IntegerAction W) :
      Q.mass a*(∑ x_1, (fiberUpdate (integerTaggedArrivalLaw G W (.pop x U k hk)) none a).mass x_1*
        scoreSum f (retainedPayload x_1)) =
      (scoreSum f B/B.card)*(Q.mass a*(eventTagCount a:ℝ)) := by
    by_cases hPos : 0<Q.mass a
    · obtain ⟨m,rfl,hmB,hmk,hR⟩:=hQ a hPos
      rw [integer_child_fiber_physical G W x U k hk m hCap hmB hmk hR]
      have hE : ∑ z, (mapLaw (retainedSliceLaw B m.val hmB) (fun C=>some (Sum.inl C : Finset V⊕V))).mass z*
          scoreSum f (retainedPayload z) =((m.val:ℝ)/B.card)*scoreSum f B := by
        change pathMean (mapLaw (retainedSliceLaw B m.val hmB) (fun C=>some (.inl C)))
          (fun z=>scoreSum f (retainedPayload z)) = _
        rw [pathMean_mapLaw]
        exact uniform_physical_score_mean f B m.val hmB
      rw [hE]
      change Q.mass (some m)*((m.val:ℝ)/B.card*scoreSum f B)=
        scoreSum f B/B.card*(Q.mass (some m)*m.val)
      ring
    · have hz : Q.mass a=0 := le_antisymm (le_of_not_gt hPos) (Q.nonneg a)
      simp [hz]
  simp_rw [he]
  rw [←mul_sum]
  ring

#print axioms lifted_physical_pop_score_mean
end
end JSP960.CriticalQuery.FixedSample

