module

public import Response.Regular.TwinCentres
public import Response.Regular.CentreBounds
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

def Limits (k n : ℕ) (p δ : ℝ) :=
  Y p k (n+1)/Z p k (n+1) ≤ δ/2 ∧ 0.495 ≤ k*(Y p k (n+1)/Z p k (n+1))

theorem limits (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) → Limits k n p δ := by
  refine window_transfer C (fun k _ p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5))) (fun k n p => Limits k n p δ) ?_
  intro α f r j p hr hj g
  have h := band_of_interval hr g
  have y := plus_one_window hr hj
  filter_upwards [(soft_zero hr y h).eventually (gt_mem_nhds (by positivity : 0 < δ/2)),
    (soft_limit hr y h).eventually (lt_mem_nhds (by norm_num : (0.495:ℝ)<1/2))] with i a b
  exact ⟨a.le,b.le⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n : ℕ} {p η δ : ℝ} {g : FixedInput (Fin k) n p}

theorem centre_bounds (P : StarProfile V E g η) {x : StarTape V (Fin k) (n+1)}
    (h : x ∈ typeSet V P.t) (N : 0 < Fintype.card V)
    (win : Limits k n p δ) (hd : δ ≤ 0.001) (small : exp η-1 ≤ δ/2) :
    hardFrequency k δ (centreTape x) ∧ upperHard k δ (centreTape x) ∧
    0.49 ≤ lineMass k (centreTape x) none := by
  have kk := g.many
  rw [Fintype.card_fin] at kk
  have pos : 0 < (k:ℝ) := by positivity
  have y := win.2
  have yp : 0 < Y p k (n+1)/Z p k (n+1) :=
    pos_of_mul_pos_right (by linarith only [y] : 0 < k*(Y p k (n+1)/Z p k (n+1))) pos.le
  have s : 1-δ/2 ≤ exp (-η) := by linarith only [add_one_le_exp η,add_one_le_exp (-η),small]
  have z (i : Fin k) := empirical_centre P h N (some i)
  have w := empirical_centre P h N none
  simp only [plantedLetter,Fintype.card_fin,centreHard,mul_div_cancel₀ _ pos.ne',
    sub_sub_cancel,Set.mem_Icc] at z w
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · have u := sub_le_sub_left win.1 1
    exact le_trans (by nlinarith only [sq_nonneg δ] : 1-δ ≤ (1-δ/2)*(1-δ/2))
      ((mul_le_mul s u (by linarith) (exp_pos _).le).trans (z i).1)
  · exact (z i).2.trans ((mul_le_of_le_one_right (exp_pos _).le
      (sub_le_self _ yp.le)).trans (by linarith only [small,win.1,yp]))
  · have l : 0.999 ≤ exp (-η) := by linarith only [s,hd]
    exact le_trans (by norm_num : (0.49:ℝ) ≤ 0.999*0.495)
      ((mul_le_mul l y (by norm_num) (exp_pos _).le).trans w.1)

end Response.Regular.Twin
