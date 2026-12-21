module

public import Response.SATGraph.Processing
public import Response.ER.Pinning
@[expose] public section

/-!
# Posterior sampling without an inverse supply

An acceptance kernel reweights a reference by a test J. At zero
acceptance it is allowed any dominated fallback. Its L¹ price relative
to the unnormalised weight B J is exactly |1 - B E J|. In particular
the following estimates do not deteriorate on rare, depleted pools.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {X W : Type} [Fintype X] [Fintype W]

theorem avg_sub (p : Probe.Law X) (f g : X → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem abs_avg (p : Probe.Law X) (f : X → ℝ) :
    |avg p f| ≤ avg p (fun x => |f x|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (p.nonneg i)])

theorem likelihood_nonneg (q p : Probe.Law X) (x : X) : 0 ≤ likelihood q p x :=
  div_nonneg (q.nonneg x) (p.nonneg x)

theorem avg_like {q p : Probe.Law X} (h : Dominated q p) : avg p (likelihood q p) = 1 := by
  simpa using avg_change h (fun _ => 1)

theorem likelihood_mix (p : Probe.Law X) (q : Probe.Law W) (K : W → Probe.Law X) (x : X) :
    likelihood (mix q K) p x = avg q (fun w => likelihood (K w) p x) := by
  simp only [likelihood,mix,avg,Finset.sum_div,mul_div_assoc]

/-- Normalisation identity is needed only on the reference support. -/
structure Reweights (p q : Probe.Law X) (J : X → ℝ) : Prop where
  dom : Dominated q p
  norm : ∀ x, 0 < p.w x → avg p J * likelihood q p x = J x

theorem reweight_after (p : Probe.Law X) (J : Pins.Query X) :
    Reweights p (Pins.after p J) J.bit := by
  constructor
  · intro x h
    unfold Pins.after at h
    split at h
    · dsimp at h
      exact pos_of_mul_pos_left (pos_of_mul_pos_left h
        (inv_nonneg.mpr (Pins.mem p J).1)) (J.nn x)
    · exact h
  · intro x hx
    have h := Pins.bayes p J (fun y => if y = x then 1 else 0)
    simp only [avg,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
    unfold likelihood
    rw [← mul_div_assoc]
    change Pins.prob p J * (Pins.after p J).w x / p.w x = _
    rw [h,mul_div_cancel_left₀ _ hx.ne']

theorem Reweights.exact {p q : Probe.Law X} {J : X → ℝ} (h : Reweights p q J) (B : ℝ) :
    avg p (fun x => |likelihood q p x - B*J x|) = |1-B*avg p J| := by
  calc
    _ = avg p (fun x => |1-B*avg p J| * likelihood q p x) := by
      apply sum_congr rfl
      intro x _
      rcases (p.nonneg x).eq_or_lt with hz|hx
      · simp [← hz]
      have he : likelihood q p x - B*J x = (1-B*avg p J) * likelihood q p x := by
        rw [sub_mul,one_mul,mul_assoc,h.norm x hx]
      dsimp only
      rw [he,abs_mul,abs_of_nonneg (likelihood_nonneg _ _ _)]
    _ = _ := by rw [Probe.scale,avg_like h.dom,mul_one]

theorem Reweights.approx {p q : Probe.Law X} {J : X → ℝ} (h : Reweights p q J)
    (H : X → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    avg p (fun x => |likelihood q p x - B*H x|) ≤
      |1-B*avg p H| + 2*B*avg p (fun x => |J x - H x|) := by
  have h₁ (x : X) : |likelihood q p x - B*H x| ≤
      |likelihood q p x - B*J x| + B*|J x-H x| := by
    have e := abs_sub_le (likelihood q p x) (B*J x) (B*H x)
    rwa [← mul_sub,abs_mul,abs_of_nonneg hB] at e
  have h₂ : |1-B*avg p J| ≤ |1-B*avg p H| + B*avg p (fun x => |J x-H x|) := by
    have v := abs_avg p (fun x => J x - H x)
    rw [avg_sub] at v
    apply (abs_sub_le 1 (B*avg p H) (B*avg p J)).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg hB,abs_sub_comm (avg p H)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v hB)
  apply (Probe.mono p h₁).trans
  rw [Probe.add,h.exact,Probe.scale]
  linarith

/-- First average the conditional density, then price its error. This is
a statement about what was observed, not an entropy charge on W. -/
theorem mix_L1 (p : Probe.Law X) (q : Probe.Law W) (K : W → Probe.Law X)
    (Z : W → X → ℝ) (Y : X → ℝ) :
    avg p (fun x => |likelihood (mix q K) p x - Y x|) ≤
      avg q (fun w => avg p (fun x => |likelihood (K w) p x - Z w x|)) +
        avg p (fun x => |avg q (fun w => Z w x) - Y x|) := by
  rw [Probe.swap q p,← Probe.add]
  apply Probe.mono
  intro x
  rw [likelihood_mix]
  apply (abs_sub_le _ (avg q (fun w => Z w x)) _).trans
  rw [← avg_sub]
  exact add_le_add (abs_avg _ _) le_rfl

end Response.SATGraph
