module

public import ERReportPublicTag
public import Response.ERLower.PosteriorStability
@[expose] public section

/-! Replace the tag frequency in the same (inventory, pairing, pins)
experiment. No independence between the monitored report-price and the
observed tag count is assumed. The fixed-inventory hypothesis is the
real hole-pool estimate, with guarded exceptions paid separately. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Profile Response.SATGraph
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O] {d : ℝ} {n l k : ℕ} [NeZero n]

local instance : NeZero (n * B l) := ⟨Nat.mul_ne_zero (NeZero.ne n) (B_pos l).ne'⟩

omit [Fintype A] in
theorem tagFraction_unit (x : Input l A k n) (a : Σ j : Z l, Fin (j.val+1)) :
    tagFraction x a ∈ Set.Icc (0:ℝ) 1 := by
  unfold tagFraction
  constructor
  · apply Probe.nonneg
    intro i
    split <;> norm_num
  · have h := Probe.mono (Probe.uniform _) (f := fun u =>
        if publicSlotTag x u = a then (1:ℝ) else 0) (g := fun _ => 1)
        (fun u => by split <;> norm_num)
    rwa [avg_const] at h

theorem rootTag_replace_price (hd : 0 < d) (stars : Stars l A k)
    (a : Σ j : Z l, Fin (j.val+1)) (K : Input l A k n → Probe.Law O)
    (G : Input l A k n → Prop) (v f : O → ℝ) {gap R : ℝ}
    (hgap : 0 ≤ gap) (hR : 0 ≤ R)
    (hv : ∀ o, v o ∈ Set.Icc (0:ℝ) 1) (hf : ∀ o, |f o| ≤ R)
    (hlocal : ∀ x, G x → avg (K x) (fun o => |v o - tagFraction x a|) ≤ gap) :
    let original := SATGraph.mix (inventory hd stars n) K
    let σ := (tag hd l).w a.1 / ((a.1.val:ℝ)+1)
    |avg original (fun o => v o * f o) - avg original (fun o => σ * f o)| ≤
      R * (gap + avg (inventory hd stars n) (fun x => if G x then 0 else 1) + (√(n:ℝ))⁻¹) := by
  dsimp only
  let inv := inventory hd stars n
  let σ := (tag hd l).w a.1 / ((a.1.val:ℝ)+1)
  refine (bounded_reweight_diff (SATGraph.mix inv K) f v (fun _ => σ) hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ hR
  rw [SATGraph.avg_mix]
  have e (x : Input l A k n) :
      avg (K x) (fun o => |v o - σ|) ≤
        (gap + (if G x then 0 else 1)) + |tagFraction x a - σ| := by
    refine (Probe.mono (K x) (fun o => abs_sub_le (v o) (tagFraction x a) σ)).trans ?_
    rw [Probe.add,avg_const]
    refine add_le_add ?_ le_rfl
    by_cases hx : G x
    · simpa [hx] using hlocal x hx
    · have ht := tagFraction_unit x a
      have le : (avg (K x) (fun o => |v o - tagFraction x a|)) ≤ 1 := by
        rw [← avg_const (K x) 1]
        apply Probe.mono
        intro o
        exact abs_le.mpr ⟨by linarith only [ht.2,(hv o).1],by linarith only [ht.1,(hv o).2]⟩
      simp only [hx, ite_false]
      linarith
  refine (Probe.mono inv e).trans ?_
  simp only [Probe.add,avg_const]
  exact add_le_add le_rfl (tagFrequency_inventory (n := n) hd stars a)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.rootTag_replace_price
