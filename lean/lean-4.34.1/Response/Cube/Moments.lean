module

public import Response.Cube.Endpoint
public import Mathlib.Tactic.FieldSimp
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube
variable {d : ℕ}

def edges (d : ℕ) : ℝ := Fintype.card (Edge d)
def count (ω : Outcome d) : ℝ := (early ω).card
def one (e : Edge d) (ω : Outcome d) : ℝ := if e ∈ early ω then 1 else 0
def two (e f : Edge d) (ω : Outcome d) : ℝ := one e ω * one f ω

theorem count_eq : (count : Outcome d → ℝ) = ∑ e, one e := by
  funext ω
  rw [Finset.sum_apply]
  simp [one,count]

theorem count_sq : (fun ω : Outcome d => count ω ^ 2) =
    ∑ e, ∑ f, two e f := by
  funext ω
  rw [sq,count_eq,Finset.sum_apply,Finset.sum_apply, sum_mul]
  apply sum_congr rfl
  intro e _
  rw [mul_sum,Finset.sum_apply]
  rfl

theorem first_moment (S : Sampling d) (α δ : ℝ)
    (h1 : ∀ e, α*(1-δ) ≤ S.E (one e)) :
    edges d * α * (1-δ) ≤ S.E count := by
  rw [count_eq,map_sum]
  have h := sum_le_sum (s := univ) fun e _ => h1 e
  simpa [edges,mul_assoc] using h

theorem second_moment (S : Sampling d) (α δ : ℝ) (hd : 0 ≤ δ)
    (h2 : ∀ e f, e ≠ f → S.E (two e f) ≤ α^2*(1+δ)) :
    S.E (fun ω => count ω ^ 2) ≤ edges d + (edges d * α)^2 * (1+δ) := by
  rw [count_sq,map_sum]
  have aux : ∀ e f : Edge d,
      S.E (two e f) ≤ (if e = f then 1 else 0) + α^2*(1+δ) := by
    intro e f
    by_cases eq : e = f
    · subst f
      rw [ite_eq_left rfl]
      have he : two e e ≤ fun _ => (1:ℝ) := by
        intro ω
        unfold two one
        split <;> norm_num
      have l := S.mono he
      rw [S.unit] at l
      exact l.trans (le_add_of_nonneg_right (by positivity))
    · simpa [eq] using h2 e f eq
  calc
    _ ≤ ∑ e : Edge d, ∑ f : Edge d, ((if e = f then (1:ℝ) else 0) + α^2*(1+δ)) := by
      apply sum_le_sum
      intro e _
      rw [map_sum]
      exact sum_le_sum fun f _ => aux e f
    _ = _ := by
      simp [sum_add_distrib,edges]
      ring

theorem risk_bound (S : Sampling d) (α δ : ℝ) (hd : 0 ≤ δ) (hp : 0 < edges d * α)
    (h1 : ∀ e, α*(1-δ) ≤ S.E (one e))
    (h2 : ∀ e f, e ≠ f → S.E (two e f) ≤ α^2*(1+δ)) :
    S.E (risk (edges d * α)) ≤ 4 * edges d / (edges d * α)^2 + 12 * δ := by
  let μ := edges d * α
  have eq : (risk μ : Outcome d → ℝ) =
      ((μ/2)^2)⁻¹ • ((fun ω => count ω ^ 2) - (2*μ) • count + μ^2 • (fun _ => (1:ℝ))) := by
    funext ω
    simp only [risk,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,count,div_eq_mul_inv]
    ring
  change S.E (risk μ) ≤ 4 * edges d / μ^2 + 12 * δ
  rw [eq,map_smul,map_add,map_sub,map_smul,map_smul,S.unit,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have h : 0 < μ := hp
  apply le_trans (b := ((μ/2)^2)⁻¹ * (edges d + 3*μ^2*δ))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a : μ * (1-δ) ≤ S.E count := first_moment S α δ h1
    have b : S.E (fun ω => count ω ^ 2) ≤ edges d + μ^2*(1+δ) :=
      second_moment S α δ hd h2
    nlinarith [mul_le_mul_of_nonneg_left a h.le]
  · exact le_of_eq (by field_simp; ring)

theorem risk_limit (S : ∀ d, Sampling d) (α δ : ℕ → ℝ)
    (hd : ∀ᶠ d in atTop, 0 ≤ δ d)
    (hp : ∀ᶠ d in atTop, 0 < edges d * α d)
    (h1 : ∀ᶠ d in atTop, ∀ e, α d * (1-δ d) ≤ (S d).E (one e))
    (h2 : ∀ᶠ d in atTop, ∀ e f, e ≠ f → (S d).E (two e f) ≤ (α d)^2*(1+δ d))
    (hδ : Tendsto δ atTop (nhds 0))
    (hdiag : Tendsto (fun d => 4 * edges d / (edges d * α d)^2) atTop (nhds 0)) :
    Tendsto (fun d => (S d).E (risk (edges d * α d))) atTop (nhds 0) := by
  have h := hdiag.add (hδ.const_mul 12)
  rw [mul_zero,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards with d
    have l : (0 : Outcome d → ℝ) ≤ risk (edges d * α d) := by
      intro ω
      change 0 ≤ risk _ _
      unfold risk
      positivity
    simpa using (S d).mono l
  · filter_upwards [hd,hp,h1,h2] with d h3 h4 h5 h6
    exact risk_bound (S d) _ _ h3 h4 h5 h6

end Response.Cube
