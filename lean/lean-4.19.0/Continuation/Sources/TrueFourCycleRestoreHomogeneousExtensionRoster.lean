module

public import TrueFourCycleRestoreHomogeneousExtensionMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity.SameM
open scoped Topology BigOperators Classical
noncomputable section

theorem restore_homo_extension_has_literal_bins (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :
    let G := host (physicalCompleteGraph n) w
    cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈G then restoreHomogeneousAxisTerm n G a b c d else 0) =
      ∑ v : HigherOffTuple n,∑ M : Finset (Fin 6),restoreHomogeneousExtCell n v M w := by
  intro G
  unfold cycleFold
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>?_
  let v : HigherOffTuple n := (a,b,c,d)
  let M := higherOffNativeCell G v
  change (if distinctCycle a b c d then
      if edge b.val d.val∈G then restoreHomogeneousAxisTerm n G a b c d else 0 else 0) =
    ∑ A : Finset (Fin 6),restoreHomogeneousExtCell n v A w
  rw [Finset.sum_eq_single M]
  · have hA : (1:Fin 6)∈M ↔ edge a.val c.val∈G := by simp [M,higherOffNativeCell,higherOffSixEdges,v]
    have hB : (4:Fin 6)∈M ↔ edge b.val d.val∈G := by simp [M,higherOffNativeCell,higherOffSixEdges,v]
    have hZero (h : edge a.val c.val∉G) : restoreHomogeneousAxisTerm n G a b c d=0 := by
      have h₁ : prefixAdjacency G a c=0 := by
        unfold prefixAdjacency
        exact ite_eq_right (fun H => h H.2)
      have h₂ : prefixAdjacency G c a=0 := by rw [prefixAdjacency_symm G c a]; exact h₁
      unfold restoreHomogeneousAxisTerm restoreSingleGateActualAxis
      simp only [restoreSingleAxis,restoreTWeight,h₁,h₂,mul_zero,zero_mul,zero_add]
      simp [restoreChordAxisCount,h]
    by_cases hd : distinctCycle a b c d <;> by_cases ha : edge a.val c.val∈G <;>
      by_cases hb : edge b.val d.val∈G <;>
        first
        | exact (by have hz := hZero ha; simp [restoreHomogeneousExtCell,v,M,G,hd,ha,hb,hz,hA,hB])
        | simp [restoreHomogeneousExtCell,v,M,G,hd,ha,hb,hA,hB]
  · intro A _ hAM
    simp [restoreHomogeneousExtCell,show A≠higherOffNativeCell G v from hAM,G]
  · simp

theorem eventually_restore_homogeneous_extension_mean :
    ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈host (physicalCompleteGraph n) w then
          restoreHomogeneousAxisTerm n (host (physicalCompleteGraph n) w) a b c d else 0)| else 0)≤
        1408*(n:ℝ)^(106/100:ℝ) := by
  filter_upwards [eventually_restore_homogeneous_ext_cell,eventually_ge_atTop (1:ℕ)] with n hCell hn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let F (w : PrefixTrace (lowerCommonSteps n)) :=
    cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈host (physicalCompleteGraph n) w then
      restoreHomogeneousAxisTerm n (host (physicalCompleteGraph n) w) a b c d else 0)
  refine (higher_off_accepted_abs_roster_aggregate (restorePrefixLaw n) (restoreCommonGuard n)
    (fun w v M=>restoreHomogeneousExtCell n v M w) F
    (fun (_ : HigherOffTuple n) (_ : Finset (Fin 6))=>22*(n:ℝ)^(-294/100:ℝ))
    (fun w _ _=>restore_homo_extension_has_literal_bins n w) hCell).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  rw [show (n:ℝ)*(n*(n*n))=(n:ℝ)^4 by ring,←Real.rpow_natCast (n:ℝ) 4]
  calc
    _ = (1408:ℝ)*((n:ℝ)^(4:ℝ)*(n:ℝ)^(-294/100:ℝ)) := by norm_num; ring
    _ = _ := by rw [←Real.rpow_add hN]; norm_num

end
end JSP960.TrueFourCycle
