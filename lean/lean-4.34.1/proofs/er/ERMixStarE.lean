module

public import ERMixStarOK
@[expose] public section

/-! Linear expectation and comparison on the Poisson experiment. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

theorem E_scale (x : ℝ) (f : Sample G → ℝ) :
    E G d (fun s => x * f s) = x * E G d f := by
  unfold E
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [Probe.scale,mul_left_comm]

theorem E_div (x : ℝ) (f : Sample G → ℝ) :
    E G d (fun s => f s / x) = E G d f / x := by
  simp only [div_eq_inv_mul,E_scale]

theorem E_mul_const (x : ℝ) (f : Sample G → ℝ) :
    E G d (fun s => f s * x) = E G d f * x := by
  simp only [mul_comm _ x,E_scale]

variable {d}

theorem E_const (hd : 0 ≤ d) (x : ℝ) :
    E G d (fun _ => x) = x := by
  unfold E
  simp only [avg_const]
  simpa using ((mass_total hd).mul_right x).tsum_eq

variable {G} {f g : Sample G → ℝ}

theorem E_add (hd : 0 ≤ d) (hf : OK G f) (hg : OK G g) :
    E G d (fun s => f s + g s) = E G d f + E G d g := by
  unfold E
  simp only [Probe.add,mul_add]
  exact (hf.summable hd).tsum_add (hg.summable hd)

theorem E_sub (hd : 0 ≤ d) (hf : OK G f) (hg : OK G g) :
    E G d (fun s => f s - g s) = E G d f - E G d g := by
  unfold E
  simp only [avg_sub,mul_sub]
  exact (hf.summable hd).tsum_sub (hg.summable hd)

theorem E_mono (hd : 0 ≤ d) (hf : OK G f) (hg : OK G g) (le : ∀ s, f s ≤ g s) :
    E G d f ≤ E G d g :=
  (hf.summable hd).tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (Probe.mono _ (fun y => le ⟨n,y⟩)) (mass_nonneg hd _)) (hg.summable hd)

theorem E_nonneg (hd : 0 ≤ d) (hf : ∀ s, 0 ≤ f s) : 0 ≤ E G d f :=
  tsum_nonneg fun n => mul_nonneg (mass_nonneg hd n) (Probe.nonneg _ (fun y => hf ⟨n,y⟩))

theorem E_sum (hd : 0 ≤ d) {ι : Type} (B : Finset ι) {u : ι → Sample G → ℝ}
    (hu : ∀ i ∈ B, OK G (u i)) :
    E G d (fun s => ∑ i ∈ B, u i s) = ∑ i ∈ B, E G d (u i) := by
  induction B using Finset.induction_on with
  | empty => simp [E_const G hd]
  | @insert a B ha ih =>
    have hB : ∀ i ∈ B, OK G (u i) := fun i hi => hu i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [E_add hd (hu a (mem_insert_self _ _)) (OK.sum B hB),ih hB]

#print axioms E_sum
#print axioms E_mono
end Response.ERLower.Mixed
