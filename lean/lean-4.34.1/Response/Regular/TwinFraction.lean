module

public import Response.Regular.TwinDrop
public import Response.Regular.TwinErrors
public import Response.Regular.ProfileExpansion
@[expose] public section

open Finset Real Filter Topology Equiv
open Response.Regular.Residual Response.Regular.Coloured
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

set_option maxHeartbeats 800000 in
theorem fraction (C : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, exp η-1 ≤ δ/2 →
      ∀ {j ρ} (S : Settings k n j δ ρ),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)), Fintype.card V = N →
        testedMean φ (typeSet V P.t)
          (fun σ m h => ¬ NoLargeChanges (groupedNet φ σ) m h k δ (radius S.α N)) ≤
          exp (N*(-S.α/16)) * testedMean φ (typeSet V P.t) (fun _ _ _ => True) →
        c * testedMean φ (typeSet V P.t) (fun _ _ _ => True) ≤
          permAvg (fun σ => ((family S P φ σ).card:ℝ)) := by
  filter_upwards [forest_lower C,isolation_loss C hd hu,block_loss C,
    eventually_ge_atTop (6:ℕ)] with k tree iso block hk
  intro n p win input g η small j ρ S
  have he : η ≤ 1 := by linarith only [add_one_le_exp η,small,hu]
  obtain ⟨c,hc,f⟩ := tree n p win input g η he
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [f,iso n p win input g η small,sparse_loss hk n input g he S.L,
    errors S (constant k n p η) hc,eventually_gt_atTop (0:ℕ)] with N a b d z pos
  intro V E _ _ _ _ P φ card e
  subst N
  have kk : 0 < k := by omega
  have ap := S.ap
  have tp := S.tp
  have er := block n p win input g η he P φ (s:=(S.τ*Fintype.card V)^2/(2*k)) pos (by positivity)
  have short := d P φ (s:=S.α*Fintype.card V) rfl (by positivity)
  have t := (a P φ rfl).trans (drop P φ δ (radius S.α (Fintype.card V))
    (isolatedFloor k (Fintype.card V)) S.L (S.α*Fintype.card V) (S.τ*Fintype.card V))
  have p0 : 0 ≤ testedMean φ (typeSet V P.t) (fun _ _ _ => True) := by
    unfold testedMean
    positivity
  unfold family
  linarith only [t,mul_le_mul_of_nonneg_right z p0,b P φ rfl,er,short,e]

end Response.Regular.Twin
