module

public import Response.SAT.Mass
@[expose] public section
open Finset Complex
noncomputable section
namespace Response.SAT.Disk
variable {ι : Type} [Fintype ι]
variable {c u v : ι → ℝ} {a b δ : ℝ} {p : ℂ} {μ ν : Hits}

theorem finite_at {f : ι → ℂ → ℂ} (h : ∀ i, AnalyticAt ℂ (f i) p) :
    AnalyticAt ℂ (fun z => ∑ i, f i z) p := by
  convert (Finset.analyticAt_sum univ (fun i _ => h i)) using 1
  funext z
  rw [Finset.sum_apply]

theorem response_at {A B : ℂ → ℂ}
    (h : ∀ i j, AnalyticAt ℂ
      (fun z => kernel (A z) (B z) (u i) (v i) (u j) (v j)) p) :
    AnalyticAt ℂ (fun z => response c u v (A z) (B z)) p := by
  unfold response quadratic
  apply finite_at
  intro i
  apply finite_at
  intro j
  have hc : AnalyticAt ℂ (fun _ : ℂ => ((c i * c j : ℝ) : ℂ)) p := analyticAt_const
  exact hc.mul (h i j)

theorem Close.left (h : Close μ ν δ) (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    ‖avg μ (fun z => response c u v ((a:ℂ)*(1-z)) b) -
     avg ν (fun z => response c u v ((a:ℂ)*(1-z)) b)‖ ≤ 8*stdNorm c u v*δ := by
  have hh : 0 ≤ stdNorm c u v := std_pos hu hv c
  apply h.disk _ (by positivity) (fun _ hp => left_disk hc hu hv ha hb hp)
  intro z hz
  apply response_at (A := fun z => (a:ℂ)*(1-z)) (B := fun _ => b)
  intro i j
  exact kernel_at (A := fun z => (a:ℂ)*(1-z)) (B := fun _ => b)
    (dc_ne ha hb (hu i) (hu j) hz) (dc_ne ha hb (hv i) (hv j) hz)
    (dn_left ha hb (hu i) (hu j) hz) (dn_left ha hb (hv i) (hv j) hz)
    (by fun_prop) analyticAt_const

theorem Close.right (h : Close μ ν δ) (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    ‖avg μ (fun z => response c u v a ((b:ℂ)*(1-z))) -
     avg ν (fun z => response c u v a ((b:ℂ)*(1-z)))‖ ≤
      (4+64/9)*stdNorm c u v*δ := by
  have hh : 0 ≤ stdNorm c u v := std_pos hu hv c
  apply h.disk _ (by positivity) (fun _ hp => right_disk hc hu hv ha hb hp)
  intro z hz
  apply response_at (A := fun _ => a) (B := fun z => (b:ℂ)*(1-z))
  intro i j
  apply kernel_at (A := fun _ => a) (B := fun z => (b:ℂ)*(1-z))
  · rw [dc_swap]; exact dc_ne hb ha (hu j) (hu i) hz
  · rw [dc_swap]; exact dc_ne hb ha (hv j) (hv i) hz
  · exact dn_right ha hb (hu i) (hu j) hz
  · exact dn_right ha hb (hv i) (hv j) hz
  · exact analyticAt_const
  · fun_prop
end Response.SAT.Disk
#print axioms Response.SAT.Disk.Close.left
#print axioms Response.SAT.Disk.Close.right
