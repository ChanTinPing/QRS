module

public import Response.Regular.DotRegularLowActualRow
public import Response.Regular.DotRegularLowTail
public import Response.Regular.DotRegularLowRate
@[expose] public section

noncomputable section
open Real Finset
open scoped Classical
namespace Response.Regular.LowDegree

def degreeGap (D : ℝ) : ℝ := (2/(D-2))*(1-2/(D-2))^2*(2/D)*(1-2/D)/4

theorem degreeGap_bounds {D : ℝ} (hd : 4 < D) : 0 < degreeGap D ∧ degreeGap D < 2 := by
  have hD : 0 < D := by linarith
  have hD2 : 0 < D-2 := by linarith
  have hp : 0 < 2/D := by positivity
  have hp1 : 2/D < 1 := (div_lt_iff₀ hD).2 (by linarith)
  have hs : 0 < 2/(D-2) := by positivity
  have hs1 : 2/(D-2) < 1 := (div_lt_iff₀ hD2).2 (by linarith)
  unfold degreeGap
  constructor
  · positivity
  · have h : (1-2/(D-2))^2 ≤ 1 := by nlinarith [mul_nonneg hs.le (show 0 ≤ 1-2/(D-2) by linarith)]
    have b : (2/(D-2))*(1-2/(D-2))^2*(2/D)*(1-2/D) ≤ 1*1*1*1 := by
      gcongr
      linarith
    linarith

theorem actual_overlap_uniform_moment (D : ℕ) (hd : 4 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ a : Layout D n,
      ∑ b, layoutWeight D n *
        exp ((2-degreeGap D)*(n:ℝ)*berKL ((layoutOverlap a b : ℝ)/(2*n)) (2/D)) ≤ C := by
  have eD : 4 < (D:ℝ) := by exact_mod_cast hd
  have hD : 0 < (D:ℝ) := by linarith
  have hp : 0 < 2/(D:ℝ) := by positivity
  have hp1 : 2/(D:ℝ) < 1 := (div_lt_iff₀ hD).2 (by linarith)
  obtain ⟨hδ,hδ1⟩ := degreeGap_bounds eD
  let l := 1-degreeGap D/2
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hl1 : l < 1 := by dsimp [l]; linarith
  have hl2 : exp (l-1) < 1 := by
    simpa only [exp_zero] using (exp_lt_exp).2 (show l-1 < (0:ℝ) by linarith)
  refine ⟨2*exp l/(1-exp (l-1)),div_pos (by positivity) (by linarith),?_⟩
  intro n hn a
  let q (b : Layout D n) := (layoutOverlap a b:ℝ)/(2*n)
  let N : ℝ := 2*n
  have H : 0 < N := by dsimp [N]; positivity
  have hq (b) : 0 ≤ q b ∧ q b ≤ 1 := by
    exact ⟨by dsimp [q]; positivity,
      (div_le_iff₀ H).2 (by rw [one_mul]; dsimp [N]; exact_mod_cast actual_layout_overlap_le a b)⟩
  have wpos (_b : Layout D n) : 0 ≤ layoutWeight D n := by unfold layoutWeight; positivity
  have id (b) : N*q b = (layoutOverlap a b:ℝ) := by
    change N*((layoutOverlap a b:ℝ)/N) = _
    field_simp [H.ne']
  have hg (t : ℝ) :
      (∑ b : Layout D n,layoutWeight D n * exp (t*(N*q b))) ≤
        exp (N*log (1-2/(D:ℝ)+(2/(D:ℝ))*exp t)) := by
    simp_rw [id]
    simpa [N] using actual_layout_overlap_exp (show 2 ≤ D by omega) a t
  let T (b : Layout D n) := N*berKL (q b) (2/(D:ℝ))
  have hT (b) : 0 ≤ T b := by
    dsimp [T]
    exact mul_nonneg H.le ((by positivity : (0:ℝ) ≤ (q b - 2/(D:ℝ))^2/4).trans
      (berKL_lower (hq b).1 (hq b).2 hp hp1))
  have B := finite_exponential_moment_of_tail (fun _ : Layout D n => layoutWeight D n) T wpos hT l hl hl1
    (fun u => finite_berKL_tail (fun _ : Layout D n => layoutWeight D n) q wpos hq N (2/(D:ℝ)) u H.le hp hp1 hg)
  convert B using 1
  apply Finset.sum_congr rfl
  intro b _
  unfold T l N
  congr 2
  ring

#print axioms actual_overlap_uniform_moment
end Response.Regular.LowDegree