module

public import RegularPlantedScale
@[expose] public section

/-! No tilted cycle or prescribed matching estimates are assumed. A
shrinking star-histogram window and convergence of its total mass suffice. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

private theorem average_limit {Y : ℕ → Type} [∀ n, Fintype (Y n)]
    {l : Filter ℕ} (a f : (n : ℕ) → Y n → ℝ) (z : ℝ)
    (nn : ∀ n y, 0 ≤ a n y) (total : Tendsto (fun n => ∑ y, a n y) l (𝓝 1))
    (lim : ∀ ε > 0, ∀ᶠ n in l, ∀ y, a n y ≠ 0 → |f n y - z| < ε) :
    Tendsto (fun n => ∑ y, a n y * f n y) l (𝓝 z) := by
  have t : Tendsto (fun n => ∑ y, a n y * (f n y - z)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [total.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
      lim (ε/2) (half_pos he)] with n h hn
    rw [Real.dist_eq,sub_zero]
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum
      (g:=fun y => a n y * (ε/2)) fun y _ => ?_).trans_lt ?_)
    · by_cases eq : a n y = 0
      · simp [eq]
      rw [abs_mul,abs_of_nonneg (nn n y)]
      exact mul_le_mul_of_nonneg_left (hn y eq).le (nn n y)
    · rw [← sum_mul]
      exact (mul_lt_mul_of_pos_right h (half_pos he)).trans_eq (by ring)
  have e := t.add (total.mul_const z)
  simpa only [one_mul,zero_add,mul_sub,sum_sub_distrib,← sum_mul,sub_add_cancel] using e

variable {W A : Type} [Fintype W] [DecidableEq W] [DecidableEq A] {d : ℕ}
    (τ : (n : ℕ) → socket n d → socket n d) (rev : A → A) (port : W → Fin d → A)
    (tilt : ℕ → (W → ℕ) → ℝ) (π : W → ℝ) (p : A → ℝ)

def Central : Prop :=
  ∀ w, ∀ ε > 0, ∀ᶠ n in admissible d, ∀ y : Fin n → W,
    tilt n (histogram y) ≠ 0 → |(histogram y w:ℝ)/n - π w| < ε

variable (hπ : ∀ w, 0 ≤ π w)
    (hport : ∀ w i, (∑ z, π z * letterCounts port z (rev (port w i))) = d*p (port w i))
    (support : ∀ᶠ n in admissible d, ∀ y : Fin n → W, tilt n (histogram y) ≠ 0 →
      ∀ w, π w = 0 → histogram y w = 0)
    (central : Central (d:=d) tilt π)

include hπ hport support central in
private theorem uniform_formula (r : ℕ) (z : Formula W) (hz : z ∈ formulas rev port π p r) :
    ∀ ε > 0, ∀ᶠ n in admissible d, ∀ y : Fin n → W,
      tilt n (histogram y) ≠ 0 → |z.1 n (histogram y) - z.2| < ε := by
  let T := Σ n : ℕ, Fin n → W
  let S : Set T := {a | tilt a.1 (histogram a.2) ≠ 0}
  let l := comap (Sigma.fst : T → ℕ) (admissible d) ⊓ principal S
  have ht : Tendsto (Sigma.fst : T → ℕ) l (admissible d) := tendsto_comap.mono_left inf_le_left
  have yes : ∀ᶠ a in l, tilt a.1 (histogram a.2) ≠ 0 :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  let H (a : T) := histogram a.2
  have freq (w) : Tendsto (fun a : T => (H a w:ℝ)/a.1) l (𝓝 (π w)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [ht.eventually (central w ε he),yes] with a ha hy
    exact (Real.dist_eq _ _).trans_lt (ha _ hy)
  have sup : ∀ᶠ a in l, ∀ w, π w = 0 → H a w = 0 := by
    filter_upwards [ht.eventually support,yes] with a ha hy
    exact ha _ hy
  have e := formula_tendsto (ht.mono_right (show admissible d ≤ atTop from inf_le_left))
    freq hπ hport sup r z hz
  intro ε he
  have u := Metric.tendsto_nhds.mp e ε he
  unfold l at u
  rw [eventually_inf_principal,eventually_comap] at u
  filter_upwards [u] with n hn y hy
  exact (Real.dist_eq _ _).symm.trans_lt (hn ⟨n,y⟩ rfl hy)

theorem atomLaw
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (hπ : ∀ w, 0 ≤ π w)
    (hport : ∀ w i, (∑ z, π z * letterCounts port z (rev (port w i))) = d*p (port w i))
    (htilt : ∀ n h, 0 ≤ tilt n h)
    (support : ∀ᶠ n in admissible d, ∀ y : Fin n → W, tilt n (histogram y) ≠ 0 →
      ∀ w, π w = 0 → histogram y w = 0)
    (central : Central (d:=d) tilt π)
    (total : Tendsto (fun n => ∑ ω, density (τ n) rev port (tilt n) ω)
      (admissible d) (𝓝 1)) :
    Marked.AtomLaw (fun n => density (τ n) rev port (tilt n)) (fun n ω => mate (τ n) ω.2)
      (fun _ ω => ω.1) π (kernel d rev port p) := by
  intro r
  let F (n) := base (τ n) rev port (tilt n)
  have nn (n y) : 0 ≤ F n y := mul_nonneg (htilt _ _)
    (sum_nonneg fun _ _ => by split <;> norm_num)
  have mass : Tendsto (fun n => ∑ y, F n y) (admissible d) (𝓝 1) :=
    total.congr fun n => (base_total (τ n) rev port (tilt n)).symm
  let err (z : Formula W) (n : ℕ) := |(∑ y, F n y * z.1 n (histogram y)) - z.2|
  have lim (z : Formula W) (hz : z ∈ formulas rev port π p r) :
      Tendsto (err z) (admissible d) (𝓝 0) := by
    have u := uniform_formula rev port tilt π p hπ hport support central r z hz
    have t := average_limit F (fun n y => z.1 n (histogram y)) z.2 nn mass (by
      intro ε he
      filter_upwards [u ε he] with n hn y hy
      exact hn y fun eq => hy (by simp [F,base,eq]))
    simpa only [sub_self,abs_zero] using (t.sub_const z.2).abs
  refine ⟨fun n => ∑ z ∈ formulas rev port π p r, err z n,?_,?_⟩
  · simpa only [sum_const_zero] using tendsto_finsetSum (formulas rev port π p r) lim
  filter_upwards [pairs] with n hp P card _ nd x
  obtain ⟨z,hz,eq,ev⟩ := formula rev port π p P x
  rw [← card]
  have pos : (n.descFactorial (vertices P).card:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr
      (show (vertices P).card ≤ n by simpa using (vertices P).card_le_univ)).ne'
  have e : (n:ℝ)^P.card * atom (τ n) rev port (tilt n) P x =
      ∑ y, F n y * z.1 n (histogram y) := by
    have a := atom_exact (τ n) rev port (tilt n) hp.1 hp.2 P nd x
    rw [(eq_div_iff pos).mpr ((mul_comm _ _).trans a),div_eq_mul_inv,Finset.sum_mul,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [eq]
    unfold F
    ring
  refine le_trans (b := err z n) (le_of_eq ?_)
    (single_le_sum (f:=fun t => err t n) (fun _ _ => abs_nonneg _) hz)
  unfold err
  rw [ev,← e]
  unfold atom
  refine congrArg abs (congrArg (· - _) (congrArg (_ * ·) (sum_congr rfl fun ω _ => ?_)))
  split_ifs with h h h <;> first | rfl | contradiction

#print axioms atomLaw
end Response.Regular.PairingLimit.Planted
