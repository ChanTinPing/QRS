import Response.ER.Raw
import Response.ER.Diag
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {n k : ℕ}

theorem zero_feasible (G : Edges n) :
    feasible (Fin k) G 0 ↔ Response.ER.proper k G := by
  constructor
  · rintro ⟨σ,hc,hσ⟩
    have he : ∀ x, ∃ i, σ x = some i := by
      intro x
      cases hx : σ x with
      | none =>
        have hm : x ∈ gone σ := by simp [gone,hx]
        exact False.elim ((not_lt.mpr hc) (card_pos.mpr ⟨_,hm⟩))
      | some i => exact ⟨i,rfl⟩
    choose c ht using he
    refine ⟨c,fun e h h' => ?_⟩
    rcases hσ e h (c e.1) with h1|h2
    · exact h1 (ht _)
    exact h2 ((ht _).trans (congrArg some h'.symm))
  · rintro ⟨c,hc⟩
    refine ⟨fun x => some (c x),by simp [gone],?_⟩
    intro e he i
    by_cases h : c e.1 = i
    · exact Or.inr (fun h' => hc e he (h.trans (Option.some.inj h').symm))
    exact Or.inl (fun h' => h (Option.some.inj h'))

theorem win_eq (G : Edges n) : win (Fin k) 0 G = Response.ER.good k G := by
  rw [win,Pi.sub_apply,Pi.one_apply,lost_eq]
  have he := (energy_le (Fin k) (G := G) (j := 0)).trans (zero_feasible G)
  unfold Response.ER.good
  split <;> split <;> first | norm_num; done | tauto

theorem legal_edge (G : Edges n) (i j : Fin n) :
    legal k (edge i j G) = addEdge (legal k G) i j := by
  ext σ
  simp only [edge,mem_legal,addEdge,mem_filter,forall_mem_insert]
  tauto

variable [Nontrivial (Fin n)]
theorem action_raw (k m : ℕ) (G : Edges n) :
    (edgeAction k (uniform n) ^ m) (payoff (Fin n) k 0) (initial (legal k G)) =
      H (raw (Fin n)) (win (Fin k) 0) m G := by
  induction m generalizing G with
  | zero => simp [H,legal_value,win_eq]
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,H_step]
    change _ = Probe.avg (Probe.uniform (Fin n)) (fun i =>
      Probe.avg (Probe.uniform (Fin n)) (fun j =>
        H (raw (Fin n)) (win (Fin k) 0) m (edge i j G)))
    simp only [edgeAction,_root_.sum_apply,_root_.smul_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,act_apply,advance_edge,← legal_edge]
    simp only [edgeAction] at ih
    simp only [ih]
    simp only [Probe.avg,uniform,Probe.uniform,Fintype.card_fin,one_div]

theorem no_loop (G : Edges n) (i : Fin n) (m : ℕ) :
    H (raw (Fin n)) (win (Fin k) 0) m (edge i i G) = 0 := by
  induction m generalizing G with
  | zero =>
    have h : ¬ Response.ER.proper k (edge i i G) := by
      rintro ⟨σ,hσ⟩
      exact hσ (i,i) (by simp [edge]) rfl
    simp only [H,pow_zero,Module.End.one_apply,win_eq,Response.ER.good,h,ite_false]
  | succ m ih =>
    rw [H_step]
    change Probe.avg (Probe.uniform (Fin n)) (fun x =>
      Probe.avg (Probe.uniform (Fin n)) (fun y =>
        H (raw (Fin n)) (win (Fin k) 0) m (edge x y (edge i i G)))) = _
    simp_rw [edge_comm _ _ i i,ih,Probe.avg_const]

theorem raw_exact (G : Edges n) (m : ℕ) :
    H (raw (Fin n)) (win (Fin k) 0) m G =
    rho (Fin n)^m * H (draw (Fin n)) (win (Fin k) 0) m G := by
  induction m generalizing G with
  | zero => simp [H]
  | succ m ih =>
    rw [H_step,H_step,pow_succ' (rho _)]
    change Probe.avg (Probe.uniform (Fin n)) (fun x =>
      Probe.avg (Probe.uniform (Fin n)) (fun y =>
        H (raw (Fin n)) (win (Fin k) 0) m (edge x y G))) =
        _ * Probe.avg (Probe.uniform (Fin n)) (fun x => (star x).L _ G)
    rw [← Probe.scale]
    apply congrArg (Probe.avg _)
    funext x
    rw [split_loop _ x,no_loop,mul_zero,add_zero]
    simp only [ih,Probe.scale,mul_assoc]
    rfl
end Response.ER.Delay
