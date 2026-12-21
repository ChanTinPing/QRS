module

public import Response.ER.DegreeLaw
public import Response.ER.Empirical
@[expose] public section
open Equiv Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I V D : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Nonempty V] [Fintype D] [DecidableEq D]

def shuffle (w : I → V) (f : (I → V) → ℝ) :=
  (∑ e : Perm I, f (w ∘ e)) / (Fintype.card (Perm I):ℝ)

theorem shuffle_mass (w : I → V) (f : (I → V) → ℝ) :
    mass I (uniform V) (histogram w) * shuffle w f =
      avg (iid (uniform V) I) (fun v => if histogram v = histogram w then f v else 0) := by
  let p := (iid (uniform V) I).w
  have he := orbit_identity p f w (by intro v e; exact Equiv.prod_comp e (fun i => (uniform V).w (v i)))
  rw [shuffle,← mul_div_assoc,div_eq_iff (by positivity),mul_comm (avg _ _) _]
  simp only [mass,avg,mul_ite,mul_zero,mul_one]
  exact he

theorem poisson_minor {d : ℝ} (hd : 0 ≤ d) (w : I → V) :
    ∏ v, poissonMass d (histogram w v) ≤ mass I (uniform V) (histogram w) := by
  rw [← poisson_degree I d _ (total w)]
  apply mul_le_of_le_one_right
  · exact Probe.nonneg _ fun _ => by split <;> norm_num
  have hx : 0 ≤ (Fintype.card V:ℝ) * d := by positivity
  exact ((mass_total hx).summable.le_tsum (Fintype.card I) (fun j _ => mass_nonneg hx j)).trans_eq (mass_total hx).tsum_eq

omit [Nonempty V] [DecidableEq I] [Fintype V] in
theorem renamed (w : I → V) (e : Perm V) :
    histogram (e.symm ∘ w) = histogram w ∘ e := by
  ext a
  simp only [Function.comp_apply,hist_sum]
  simp [Equiv.symm_apply_eq]

theorem sample_lower (w : I → V) (f : (I → V) → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hi : ∀ v (e : Perm V), f (e ∘ v) = f v)
    (h : V → D) (val : D → ℕ) (hv : Function.Injective val) (hw : histogram w = val ∘ h)
    {d : ℝ} (hd : 0 ≤ d) :
    ways V (histogram h) * ((∏ v, poissonMass d (histogram w v)) * shuffle w f) ≤
      avg (iid (uniform V) I) f := by
  let L (t : V → D) (a : I → V) := if histogram a = val ∘ t then f a else 0
  have h0 (t : V → D) (a : I → V) : 0 ≤ L t a := by unfold L; split; exact hf _; exact le_rfl
  have hs (a : I → V) : ∑ t, L t a ≤ f a := by
    by_cases he : ∃ t, histogram a = val ∘ t
    · obtain ⟨t,ht⟩ := he
      rw [sum_eq_single t]
      · simp [L,ht]
      · intro u _ hu
        have hne : histogram a ≠ val ∘ u := by
          intro he
          exact hu (funext fun x => hv (congrFun (he.symm.trans ht) x))
        simp [L,hne]
      · simp
    push Not at he
    simpa [L,he] using hf a
  apply le_trans _ (Probe.mono _ hs)
  rw [avg_sum,ways,sum_mul]
  apply sum_le_sum
  intro t _
  split
  · rename_i ht
    obtain ⟨e,rfl⟩ := same_counts ht.symm
    have he : histogram (e.symm ∘ w) = val ∘ (h ∘ e) := by rw [renamed,hw]; rfl
    have hp : (∏ v, poissonMass d (histogram (e.symm ∘ w) v)) =
        ∏ v, poissonMass d (histogram w v) := by
      rw [renamed]
      exact Equiv.prod_comp e (fun v => poissonMass d (histogram w v))
    have hsh : shuffle (e.symm ∘ w) f = shuffle w f := by
      simp only [shuffle,Function.comp_assoc,hi]
    rw [one_mul,← hp,← hsh]
    have hn : 0 ≤ shuffle (e.symm ∘ w) f :=
      div_nonneg (sum_nonneg (fun _ _ => hf _)) (by positivity)
    apply (mul_le_mul_of_nonneg_right (poisson_minor hd _) hn).trans
    rw [shuffle_mass,he]
  rw [zero_mul]
  exact Probe.nonneg _ (h0 _)
end Response.ER.Profile
