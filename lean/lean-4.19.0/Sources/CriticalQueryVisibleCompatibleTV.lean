module

public import CriticalQueryActualVisibleTV
public import CriticalQueryCanonicalPositive
@[expose] public section

/-! Local cost only has to be proved for compatible visible/fine
histories. Invalid combinations with zero true probability are never
part of a terminal bill. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]

omit [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] in
def readCompatible (out : List Z→Z→A) : List (A×Z)→Prop
  | [] => True
  | x::hs => readCompatible out hs ∧ x.1=out (hs.map Prod.snd) x.2

theorem true_joint_positive_read_compatible (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (n : ℕ) (hs : List (A×Z)) (tr : Path (A×Z) n) (hC : readCompatible out hs)
    (hPos : 0<(pathLaw (actualJointView K out) hs n).mass tr) :
    readCompatible out (finalHistory n hs tr) := by
  induction n generalizing hs with
  | zero => exact hC
  | succ n ih =>
    let p := actualJointView K out hs
    let Q := pathLaw (actualJointView K out) (tr.1::hs) n
    change 0<p.mass tr.1*Q.mass tr.2 at hPos
    have hp := pos_of_mul_pos_left hPos (Q.nonneg _)
    have hq := pos_of_mul_pos_right hPos (p.nonneg _)
    obtain ⟨z,hz,_⟩ := map_mass_pos_witness (K (hs.map Prod.snd))
      (fun z=>(out (hs.map Prod.snd) z,z)) tr.1 hp
    exact ih (tr.1::hs) tr.2 ⟨hC,by rw [←hz]⟩ hq

local instance (P : Prop) : Decidable P := Classical.propDecidable P

def compatibleCost (out : List Z→Z→A) (cost : List Z→ℝ) (hs : List (A×Z)) : ℝ :=
  if readCompatible out hs then cost (hs.map Prod.snd) else 2

omit [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] in
theorem compatible_cost_sum (out : List Z→Z→A) (cost : List Z→ℝ) (hs : List (A×Z))
    (hC : readCompatible out hs) :
    costSum (compatibleCost out cost) hs=rawCostSum cost (hs.map Prod.snd) := by
  induction hs with
  | nil => rfl
  | cons x hs ih =>
    obtain ⟨hC',_⟩ := hC
    simp only [costSum,rawCostSum,List.map_cons,compatibleCost,ite_eq_left hC',ih hC']

theorem true_raw_cost_visible_TV_on_compatible_histories
    (K : List Z→FiniteLaw Z) (out : List Z→Z→A) (L : List A→FiniteLaw A)
    (z0 : Z) (cost : List Z→ℝ)
    (hlocal : ∀ h : List (A×Z),readCompatible out h →
      hsq (mapLaw (K (h.map Prod.snd)) (out (h.map Prod.snd))) (L (h.map Prod.fst))
        ≤cost (h.map Prod.snd)) (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView K out) [] n).mass)
      (pathLaw L [] n).mass
      (probability (pathLaw K [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr))+√e) := by
  have hLocal (h : List (A×Z)) :
      hsq (mapLaw (actualJointView K out h) Prod.fst) (L (h.map Prod.fst))≤compatibleCost out cost h := by
    rw [actualJointView_visible_kernel,compatibleCost]
    split
    · exact hlocal h ‹_›
    · rw [hsq_aff]
      have hSum : 0≤aff (mapLaw (K (h.map Prod.snd)) (out (h.map Prod.snd))) (L (h.map Prod.fst)) := by
        unfold aff
        exact sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
  have h := visible_FIFO_budget (actualJointView K out) L z0 (compatibleCost out cost) hLocal n e he
  have hE :
      failMass (pathLaw (actualJointView K out) [] n)
        (fun w=>costSum (compatibleCost out cost) (finalHistory n [] w)≤e)=
        probability (pathLaw K [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr)) := by
    have hR := actualJointView_raw_event K out n [] (fun tr=>e<rawCostSum cost (finalHistory n [] tr))
    simp only [List.map_nil] at hR
    rw [←hR]
    simp only [probability,failMass,sum_filter,not_le]
    apply sum_congr rfl
    intro w _
    by_cases hp : 0<(pathLaw (actualJointView K out) [] n).mass w
    · rw [compatible_cost_sum out cost _ (true_joint_positive_read_compatible K out n [] w trivial hp),
        actualJointView_final_history,List.map_nil]
    · have hz : (pathLaw (actualJointView K out) [] n).mass w=0 :=
        le_antisymm (le_of_not_gt hp) ((pathLaw (actualJointView K out) [] n).nonneg w)
      simp [hz]
  rwa [hE] at h

#print axioms true_raw_cost_visible_TV_on_compatible_histories
end
end JSP960.CriticalQuery.Predictable
