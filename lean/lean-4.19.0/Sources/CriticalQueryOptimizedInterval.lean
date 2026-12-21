module

public import CriticalQueryActualHistoryChernoff
public import CriticalQueryActualHostBins
@[expose] public section

/-!
# Uniform optimized signed-score bound on genuinely adaptive FIFO batches
The parameters here are selected before the history, so all deterministic
query labels, iterates, and processing intervals can use a single union.
For v bounded, the output scale is b sqrt(R L), with L a logarithmic budget.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]

def intervalTilt (b v R L : ℝ) : ℝ := √(L/(v*R))/(2*b)
def intervalThreshold (b v R L : ℝ) : ℝ := 4*b*√(L/(v*R))*v*R

theorem tilted_interval_parameters (b v R L : ℝ)
    (hb : 0<b) (hv : 0<v) (hR : 0<R) (hL : 0≤L) (hLR : L≤v*R) :
    let θ := intervalTilt b v R L
    let s := intervalThreshold b v R L
    0≤θ ∧ |θ| * (2*b)≤1 ∧ 4*θ^2*b^2*v*R=L ∧ θ*s=2*L := by
  dsimp only
  let a := √(L/(v*R))
  let θ := a/(2*b)
  let s := 4*b*a*v*R
  have hV : 0<v*R := mul_pos hv hR
  have ha : 0≤a := Real.sqrt_nonneg _
  have hθ : 0≤θ := div_nonneg ha (by positivity)
  have hsq : a^2=L/(v*R) := Real.sq_sqrt (by positivity)
  have ha1 : a≤1 := by
    have hh : L/(v*R)≤1 := (div_le_one hV).mpr hLR
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  change 0≤θ ∧ |θ| * (2*b)≤1 ∧ 4*θ^2*b^2*v*R=L ∧ θ*s=2*L
  refine ⟨hθ, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg hθ, show θ*(2*b)=a from div_mul_cancel₀ _ (by positivity)]
    exact ha1
  · calc
      4*θ^2*b^2*v*R = a^2*(v*R) := by dsimp [θ]; field_simp [hb.ne']; ring
      _ = L := by rw [hsq,div_mul_cancel₀ _ hV.ne']
  · calc
      θ*s = 2*(a^2*(v*R)) := by dsimp [θ,s]; field_simp [hb.ne']; ring
      _ = 2*L := by rw [hsq,div_mul_cancel₀ _ hV.ne']

omit [Fintype I] in
theorem selected_chernoff_optimized (K : List X→FiniteLaw X) (d : List X→X→ℝ)
    (check : ℕ→Bool) (b v R L : ℝ) (hb : 0<b) (hv : 0<v) (hR : 0<R)
    (hL : 0≤L) (hLR : L≤v*R) (n j : ℕ) (h : List X)
    (hcnt : (selectedCount check n j:ℝ)≤R)
    (hmgf : ∀ t, |t| * (2*b)≤1 → ∀ hs,
      pathMean (K hs) (fun x => Real.exp (t*d hs x)) ≤ Real.exp (4*t^2*b^2*v)) :
    eventMass (pathLaw K h n)
      (fun w => intervalThreshold b v R L ≤ score d check n j h w) ≤ Real.exp (-L) := by
  let θ := intervalTilt b v R L
  let s := intervalThreshold b v R L
  let C := 4*θ^2*b^2*v
  obtain ⟨hθ,hθ1,hc,hs⟩ := tilted_interval_parameters b v R L hb hv hR hL hLR
  have hbnd := selected_chernoff K d check θ C s hθ (hmgf θ hθ1) n j h
  apply hbnd.trans
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left hcnt (show 0≤C by dsimp [C]; positivity)
  change C*R=L at hc
  change θ*s=2*L at hs
  linarith

/-- Include both signs in the finite index I. Tests may then be chosen
using the current parent/codegree column, bins, or exact prefix boundary. -/
theorem simultaneous_fifo_interval_control (K : List X→FiniteLaw X)
    (d : I→List X→X→ℝ) (check : I→ℕ→Bool) (b v R L : ℝ)
    (hb : 0<b) (hv : 0<v) (hR : 0<R) (hL : 0≤L) (hLR : L≤v*R)
    (n j : ℕ) (h : List X) (hcnt : ∀ i, (selectedCount (check i) n j:ℝ)≤R)
    (hmgf : ∀ i t, |t| * (2*b)≤1 → ∀ hs,
      pathMean (K hs) (fun x => Real.exp (t*d i hs x)) ≤ Real.exp (4*t^2*b^2*v)) :
    eventMass (pathLaw K h n)
      (fun w => ∃ i, intervalThreshold b v R L ≤ score (d i) (check i) n j h w) ≤
      (Fintype.card I:ℝ)*Real.exp (-L) := by
  apply (eventMass_exist_le _ _).trans
  have hh := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    selected_chernoff_optimized K (d i) (check i) b v R L hb hv hR hL hLR n j h
      (hcnt i) (hmgf i))
  simpa only [sum_const,nsmul_eq_mul,card_univ] using hh

#print axioms tilted_interval_parameters
#print axioms simultaneous_fifo_interval_control
end
end JSP960.CriticalQuery.Predictable
