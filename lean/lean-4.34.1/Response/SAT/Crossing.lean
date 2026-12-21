module

public import Response.SAT.Geo
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Shape
open Observation

theorem gain_deriv (x : ℝ) : HasDerivAt gain (4*x^2*(0.6225-x)) x := by
  convert (hasDerivAt_pow 3 x).mul ((hasDerivAt_id' x).const_sub 0.83) using 1
  · rfl
  norm_num
  ring

theorem up : MonotoneOn gain (Iic 0.6225) :=
  monotoneOn_of_deriv_nonneg (convex_Iic _) (fun x _ => (gain_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (gain_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(gain_deriv x).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (mem_Iic.mp (interior_subset hx))))

theorem down : AntitoneOn gain (Ici 0.6225) :=
  antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x _ => (gain_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (gain_deriv x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(gain_deriv x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (mem_Ici.mp (interior_subset hx))))

def Secants (D : ℕ → ℝ) :=
  ∀ p : ℝ, 0 < p → Monotone (fun i : ℕ => ((1-D i)/p^(i+1)-1)/((i:ℝ)+1))

theorem crossing {D : ℕ → ℝ} (hd : Monotone D) (hs : Secants D) (h₀ : D 0 ≤ 0.23)
    (h : ∃ n, 0.6225 ≤ D n) :
    ∃ p ∈ Ico (0.77:ℝ) 1, ∀ n : ℕ, gain (1-p^(n+1)) ≤ gain (D n) := by
  classical
  let m := Nat.find h
  have hm : 0.6225 ≤ D m := Nat.find_spec h
  have he : 0.77^(m+1) ≤ 1-D m := by
    have hh := hs 0.77 (by norm_num) (Nat.zero_le m)
    have hpos : 0 ≤ ((1-D 0)/0.77^((0:ℕ)+1)-1)/((↑(0:ℕ):ℝ)+1) := by
      norm_num
      linarith
    have hle := hpos.trans hh
    have ht := (le_div_iff₀ (by positivity : 0 < (0.77:ℝ)^(m+1))).mp
      (sub_nonneg.mp ((by simpa using (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp hle)))
    simpa using ht
  obtain ⟨p,hp,hpe⟩ := intermediate_value_Icc (show (0.77:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun p : ℝ => p^(m+1)) _ by fun_prop)
    (show 1-D m ∈ Icc ((0.77:ℝ)^(m+1)) (1^(m+1)) from ⟨he,by rw [one_pow]; linarith⟩)
  change p^(m+1) = 1-D m at hpe
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := hp.2.lt_of_ne (by intro ht; rw [ht,one_pow] at hpe; linarith)
  refine ⟨p,⟨hp.1,hp₁⟩,fun n => ?_⟩
  have hz : ((1-D m)/p^(m+1)-1)/((m:ℝ)+1) = 0 := by
    rw [← hpe,div_self (by positivity),sub_self,zero_div]
  rcases lt_or_ge n m with hn|hn
  · have hh := hs p hp₀ hn.le
    simp only [hz] at hh
    have ht := (div_le_iff₀ (by positivity : 0 < p^(n+1))).mp
      (sub_nonpos.mp ((by simpa using (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hh)))
    have hu : D n < 0.6225 := lt_of_not_ge (Nat.find_min h hn)
    exact up (show 1-p^(n+1) ≤ 0.6225 by linarith) hu.le (by linarith)
  have hh := hs p hp₀ hn
  simp only [hz] at hh
  have ht := (le_div_iff₀ (by positivity : 0 < p^(n+1))).mp
    (sub_nonneg.mp ((by simpa using (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hh)))
  have hu := hm.trans (hd hn)
  exact down hu (show 0.6225 ≤ 1-p^(n+1) by linarith) (by linarith)

theorem shape {D : ℕ → ℝ} (hd : Monotone D) (hs : Secants D) (h₀ : D 0 ≤ 0.23)
    (hn : ∀ i, 0 ≤ D i) {s : ℝ}
    (ht : HasSum (fun i => coeff i * gain (D i)) s) : 0 ≤ s := by
  by_cases h : ∃ n, 0.6225 ≤ D n
  · obtain ⟨p,hp,he⟩ := crossing hd hs h₀ h
    exact (total_nonneg hp).trans (hasSum_le (fun n =>
      mul_le_mul_of_nonneg_left (he n) (by unfold coeff; positivity))
      (series ⟨by linarith [hp.1],hp.2.le⟩) ht)
  refine hasSum_le (f := fun _ : ℕ => (0:ℝ)) ?_ hasSum_zero ht
  intro i
  have hh : D i < 0.6225 := lt_of_not_ge (fun h' => h ⟨i,h'⟩)
  exact mul_nonneg (by unfold coeff; positivity)
    (mul_nonneg (pow_nonneg (hn i) _) (sub_nonneg.mpr (by linarith)))
end Response.SAT.Shape
