module

public import ERReverseTrim
public import ERReverseMetric
@[expose] public section

/-! Average the distortion over bare histories. The whole shell of
depth r has a geometric cost, independently of the tree cutoff. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

def shell (H : History l) (G : Gauge H.J) (y : H.J) :=
  G.read y (fun z => distortion (H.U y) (H.U z))

def shellMean (H : History l) (G : Gauge H.J) := avg H.ν (shell H G)

theorem shellMean_nonneg (H : History l) (G : Gauge H.J) : 0 ≤ shellMean H G :=
  Probe.nonneg _ fun _ => G.nonneg _ fun _ => (distortion_gap _ _).1

theorem shell_root (H : History l) : shellMean H (Gauge.root H.J) ≤ 2 := by
  refine (Probe.mono H.ν (g:=fun _ => 2) fun y => ?_).trans_eq (avg_const _ _)
  exact sup'_le ⟨y,mem_univ _⟩ _ fun _ _ => distortion_le (by norm_num) (gap_initial _ _)

theorem shell_input (big : 3 ≤ k) (H : History l) (G : Gauge H.J)
    (b : n+1 < l+1) (u : Fin (n+1) → H.J) :
    shell (deeper hk hd H) (G.below l) (⟨⟨n+1,b⟩,u⟩ : Layer H.J l) ≤
      ∑ a, 6 * (shell H G (u a) * ∏ j, missOne k (H.U (u (a.succAbove j)))) := by
  let y : Layer H.J l := ⟨⟨n+1,b⟩,u⟩
  let f (z : Layer H.J l) := distortion (messageLaw hk H.U y) (messageLaw hk H.U z)
  change (∑ a : Fin (n+1), G.read (u a) (f ∘ Gauge.changeAt y a)) ≤ _
  refine sum_le_sum fun a _ => ?_
  let c := 6 * ∏ j, missOne k (H.U (u (a.succAbove j)))
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (prod_nonneg fun _ _ => miss_nn hk _)
  have he (v : H.J) : (f ∘ Gauge.changeAt y a) v ≤ c * distortion (H.U (u a)) (H.U v) :=
    distortion_step big H.U b u a v
  refine (G.mono _ he).trans_eq ?_
  rw [G.scale _ _ hc]
  unfold shell c
  ring

theorem shell_list (big : 3 ≤ k) {P : ER.Law} (H : History l) (mix : Mixture H.ν H.U P)
    (G : Gauge H.J) (j : Z l) :
    avg (tensor (fun _ : Fin j.val => H.ν)) (fun h =>
      shell (deeper hk hd H) (G.below l) (⟨j,h⟩ : Layer H.J l)) ≤
      6 * shellMean H G * ((j.val:ℝ) * missOne k P ^ (j.val-1)) := by
  rcases j with ⟨j,b⟩
  cases j with
  | zero =>
    have zero (u : Fin 0 → H.J) :
        shell (deeper hk hd H) (G.below l) (⟨⟨0,b⟩,u⟩ : Layer H.J l) = 0 := by
      simp only [shell,Gauge.below]
      exact sum_of_isEmpty (ι:=Fin 0) _
    refine (Probe.mono _ (g:=fun _ => 0) (fun u => (zero u).le)).trans ?_
    simp
  | succ n =>
    refine (Probe.mono _ (shell_input hd hk big H G b)).trans_eq ?_
    rw [avg_finset_sum']
    simp only [Probe.scale,tensor_bill H.ν _ (shell H G) (fun v => missOne k (H.U v)),
      mix_read H mix,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel]
    unfold shellMean
    ring

theorem shell_half {P : ER.Law} (H : History l) (mix : Mixture H.ν H.U P) (G : Gauge H.J)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) :
    shellMean (deeper hk hd H) (G.below l) ≤ 1/2 * shellMean H G := by
  have big : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith [win.size])
  have ns := shellMean_nonneg H G
  have bill := shifted_pay hd cut (fun j => missOne k P ^ j)
    (fun j => pow_nonneg (miss_nn hk P) j) (poisson_pgf d (missOne k P))
  have fee := bill.trans (mul_le_mul_of_nonneg_left (one_absence win small) (by positivity))
  have cheap : 2*d*(2/((k:ℝ)-1)^2) ≤ 0.000004 := by
    rw [show 2*d*(2/((k:ℝ)-1)^2) = 4 * (d / ((k:ℝ)-1)^2) by ring]
    linarith only [(window_small_d win).2]
  let f (x : Layer H.J l) := shell (deeper hk hd H) (G.below l) x
  have eq : shellMean (deeper hk hd H) (G.below l) =
      avg (tag hd l) (fun j => avg (tensor (fun _ : Fin j.val => H.ν)) (fun u => f ⟨j,u⟩)) := by
    change avg (grow H.ν hd l) f = _
    rw [avg,Fintype.sum_sigma,avg]
    refine sum_congr rfl fun j _ => ?_
    rw [avg,mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  rw [eq]
  refine (Probe.mono (tag hd l) (shell_list hd hk big H mix G)).trans ?_
  rw [Probe.scale]
  refine (mul_le_mul_of_nonneg_left (fee.trans cheap) (show 0 ≤ 6*shellMean H G by positivity)).trans ?_
  linarith only [ns]

theorem shell_geometric {P : ER.Law} (fixed : Fixed hk hd P l)
    (win : SoftWindow ((k:ℝ)-1) d) (small : wild P ≤ 1/((k:ℝ)-1))
    (cut : 1/2 ≤ normalizer d l) (D r : ℕ) (hr : r ≤ D) :
    shellMean (tree hk hd P l D) (osc hd hk P l D r) ≤ (1/2:ℝ)^r * 2 := by
  induction r generalizing D with
  | zero =>
    rw [osc,pow_zero,one_mul]
    exact shell_root _
  | succ r ih =>
    cases D with
    | zero => omega
    | succ D =>
      rw [osc.eq_3,pow_succ',mul_assoc]
      exact (shell_half hd hk _ (tree_exact hk hd fixed D).1 _ win small cut).trans
        (mul_le_mul_of_nonneg_left (ih D (by omega)) (by norm_num))

#print axioms shell_geometric
end Response.ERLower.WordKernel
