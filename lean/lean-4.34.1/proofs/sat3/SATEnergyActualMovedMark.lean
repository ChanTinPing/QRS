module

public import SATEnergyActualReindexedMarkLaw
public import SATEnergyActualPoissonLayerAE
@[expose] public section

/-!
# Move an arbitrary real Poisson occurrence to the appended position

After moving the chosen slot to last, all other positions occur in
their original order (literal Fin.removeNth). This lets the bound for
one appended clause pay the original slot, not just an arbitrary
fresh child with the same marginal.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def moveLastFun {n : ℕ} (j : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases j j.succAbove

theorem moveLastFun_at_last {n : ℕ} (j : Fin (n+1)) :
    moveLastFun j (Fin.last n) = j := by unfold moveLastFun; rw [Fin.lastCases_last]

theorem moveLastFun_at_kept {n : ℕ} (j : Fin (n+1)) (k : Fin n) :
    moveLastFun j k.castSucc = j.succAbove k := by unfold moveLastFun; rw [Fin.lastCases_castSucc]

theorem moveLastFun_bijective {n : ℕ} (j : Fin (n+1)) : Function.Bijective (moveLastFun j) := by
  constructor
  · intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast k =>
        rw [moveLastFun_at_last,moveLastFun_at_kept] at h
        exact (Fin.succAbove_ne j k h.symm).elim
    | cast k =>
      induction b using Fin.lastCases with
      | last =>
        rw [moveLastFun_at_last,moveLastFun_at_kept] at h
        exact (Fin.succAbove_ne j k h).elim
      | cast m =>
        rw [moveLastFun_at_kept,moveLastFun_at_kept] at h
        exact congrArg Fin.castSucc (Fin.succAbove_right_injective h)
  · intro k
    induction k using Fin.succAboveCases j with
    | x => exact ⟨Fin.last n,moveLastFun_at_last j⟩
    | p k => exact ⟨k.castSucc,moveLastFun_at_kept j k⟩

def moveLastIndex {n : ℕ} (j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (moveLastFun j) (moveLastFun_bijective j)

theorem movedSlot_is_appended (n : ℕ) (a : Fin (n+1) → WholeClauseHalf) (b : CountedReport WholeClauseHalf)
    (j : Fin (n+1)) :
    reindexOppStar (⟨n+1,a⟩,b) (moveLastIndex j) =
      appendOpposite (⟨n,Fin.removeNth j a⟩,b) (a j) := by
  apply Prod.ext
  · change (Sigma.mk (n+1) (a ∘ moveLastIndex j) : CountedReport WholeClauseHalf) =
      ⟨n+1,Fin.lastCases (a j) (Fin.removeNth j a)⟩
    apply congrArg (fun f : Fin (n+1) → WholeClauseHalf => (Sigma.mk (n+1) f : CountedReport WholeClauseHalf))
    funext k
    induction k using Fin.lastCases with
    | last =>
      change a (moveLastFun j (Fin.last n)) = @Fin.lastCases n (fun _ => WholeClauseHalf) (a j)
        (Fin.removeNth j a) (Fin.last n)
      rw [moveLastFun_at_last,Fin.lastCases_last]
    | cast k =>
      change a (moveLastFun j k.castSucc) = @Fin.lastCases n (fun _ => WholeClauseHalf) (a j)
        (Fin.removeNth j a) k.castSucc
      rw [moveLastFun_at_kept,Fin.lastCases_castSucc]
      rfl
  · rfl

theorem movedSlot_bareNormalizer (n : ℕ) (a : Fin (n+1) → WholeClauseHalf) (b : CountedReport WholeClauseHalf)
    (j : Fin (n+1)) :
    windowNormalizer (gatherStar (appendOpposite (⟨n,Fin.removeNth j a⟩,b) (a j))) =
      windowNormalizer (gatherStar (⟨n+1,a⟩,b)) := by
  rw [← movedSlot_is_appended n a b j,oppReindex_normalizer]

theorem movedSlot_rawMass (n : ℕ) (a : Fin (n+1) → WholeClauseHalf) (b : CountedReport WholeClauseHalf)
    (j : Fin (n+1)) (δ : UnitInterval) (i : Fin 3) (t : ℕ)
    (hr : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf (gatherStar (⟨n+1,a⟩,b)) c),∀ d,
      (r d).1=indexedPhysicalHalf (gatherStar (⟨n+1,a⟩,b)) c) :
    let P := gatherStar (⟨n+1,a⟩,b)
    let Q := gatherStar (appendOpposite (⟨n,Fin.removeNth j a⟩,b) (a j))
    ((rawChildHistories Q).prod (isolatedLabelLaw δ)) (rawMarkedRelaySet Q i n t) =
      ((rawChildHistories P).prod (isolatedLabelLaw δ)) (rawMarkedRelaySet P i j.val t) := by
  dsimp only
  rw [← movedSlot_is_appended n a b j]
  have h := oppReindex_marked_raw_mass (⟨n+1,a⟩,b) (moveLastIndex j) δ i (Fin.last n) t hr
  have he : (moveLastIndex j) (Fin.last n) = j := moveLastFun_at_last j
  rw [he] at h
  exact h

#print axioms movedSlot_rawMass
end Response.SATModel.EnergyBridge
