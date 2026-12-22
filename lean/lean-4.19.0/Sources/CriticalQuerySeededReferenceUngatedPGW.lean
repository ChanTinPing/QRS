module

public import CriticalQuerySeededReferenceGatedTV
public import CriticalQueryActualLateNativeReferenceForestAtomPGWStop
public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

theorem seeded_reference_known_matches_frame (s W : ℕ) (h : List (IntegerAction W)) :
    seededReferenceKnown s W h=(nativePGWFrame s W h).known := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [native_pgw_frame_cons]
    cases a <;> simp [seededReferenceKnown,ForestPlantedOrdinalFrame.step,ih]

theorem seeded_reference_known_nondecr (s W : ℕ) (h : List (IntegerAction W))
    (n : ℕ) (tr : Path (IntegerAction W) n) :
    seededReferenceKnown s W h≤seededReferenceKnown s W (finalHistory n h tr) := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rcases tr with ⟨a,tr⟩
    change seededReferenceKnown s W h≤seededReferenceKnown s W (finalHistory n (a::h) tr)
    refine le_trans ?_ (ih (a::h) tr)
    cases a <;> simp [seededReferenceKnown]

theorem seeded_gated_pgw_mass_eq_on_completion (s T W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (IntegerAction W)) (n : ℕ) (tr : Path (IntegerAction W) n)
    (hg : seededReferenceKnown s W (finalHistory n h tr)≤T) :
    (pathLaw (seededReferenceGatedPgw s T W μ hμ) h n).mass tr =
      (pathLaw (forestPlantedVisibleKernel s W μ hμ) h n).mass tr := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rcases tr with ⟨a,tr⟩
    have hN := (seeded_reference_known_nondecr s W h (n+1) (a,tr)).trans hg
    have hSame := ih (a::h) tr hg
    change (seededReferenceGatedPgw s T W μ hμ h).mass a*
      (pathLaw (seededReferenceGatedPgw s T W μ hμ) (a::h) n).mass tr =
      (forestPlantedVisibleKernel s W μ hμ h).mass a*
      (pathLaw (forestPlantedVisibleKernel s W μ hμ) (a::h) n).mass tr
    rw [hSame,seededReferenceGatedPgw,ite_eq_left hN]

theorem seeded_gated_pgw_path_vs_plain (s T W H : ℕ) (hH : 0<H) (hHT : H≤T)
    (μ : ℝ) (hμ : 0≤μ) (hμ1 : μ<1) :
    EventTVBound (pathLaw (seededReferenceGatedPgw s T W μ hμ) [] H).mass
      (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H).mass
      ((s:ℝ)/((1-μ)*(H:ℝ))+(H:ℝ)*(μ/((W:ℝ)+2))) := by
  let P := pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H
  let Q := pathLaw (seededReferenceGatedPgw s T W μ hμ) [] H
  let good (tr : Path (IntegerAction W) H) := seededReferenceKnown s W (finalHistory H [] tr)≤T
  have hSame : EventTVBound P.mass Q.mass (failMass P good) :=
    eventTVBound_same_on P Q good (fun tr ht=>(seeded_gated_pgw_mass_eq_on_completion s T W μ hμ [] H tr ht).symm)
  have hBad : failMass P good≤(s:ℝ)/((1-μ)*(H:ℝ))+(H:ℝ)*(μ/((W:ℝ)+2)) := by
    refine le_trans ?_ (add_le_add (native_pgw_unfinished_tail s W H μ hμ hμ1 hH)
      (native_pgw_overflow_tail s W H μ hμ []))
    unfold failMass eventProb
    rw [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro tr _
    have hn : 0≤(pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H).mass tr := P.nonneg tr
    by_cases hp : 0<P.mass tr
    · by_cases ho : nativePGWTapeOverflow W H tr
      · by_cases hg : good tr <;> by_cases hw : 0<forestPlantedVisibleWidth s W (finalHistory H [] tr) <;>
          simp [P,hg,ho,hw,hn]
      · by_cases hw : 0<forestPlantedVisibleWidth s W (finalHistory H [] tr)
        · by_cases hg : good tr <;> simp [P,hg,ho,hw,hn]
        · have hz : forestPlantedVisibleWidth s W (finalHistory H [] tr)=0 := Nat.eq_zero_of_not_pos hw
          have hf := native_pgw_forest_legal_of_closed T s W H hHT μ hμ tr hp ho hz
          have hK : good tr := by
            unfold good
            rw [seeded_reference_known_matches_frame]
            exact hf.2.2.1
          simp [hK,hw,ho]
    · have hz : P.mass tr=0 := le_antisymm (le_of_not_gt hp) (P.nonneg tr)
      have hz' : (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] H).mass tr=0 := hz
      simp only [hz,hz',ite_self,add_zero,le_refl]

  intro u
  rw [abs_sub_comm]
  exact (hSame u).trans hBad

#print axioms seeded_gated_pgw_path_vs_plain
end
end JSP960.CriticalQuery.FixedSample
