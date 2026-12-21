module

public import Response.SATModel.GridWeights
@[expose] public section

/-!
# Center residual to an exact stationary law in the release box

The center input is a law of survival on one warning, not a law of the
product of two independent priors. Its output, however, is a real prior.
-/

noncomputable section
namespace Response.SATModel.Field
open Real Set
open ER (Law)
open SATSign (orbitLimits orbitScale)

def Band := Set.Icc (6.4 : ℝ) 6.40018

def Room (T : Law) : Prop :=
  ∀ s ∈ orbitLimits, 0 < s.1 ∧
    (s.2.lo:ℝ) ≤ (orbitScale:ℝ) * (moment T s.1 - 0.000000026 * √(s.1:ℝ)) ∧
    (orbitScale:ℝ) * (moment T s.1 + 0.000000026 * √(s.1:ℝ)) ≤ (s.2.hi:ℝ)

def fixedBall (T : Law) := Cell gridWeight (vector T) 0.000000003

/-- These are local numerical obligations only. No scalar fixed point,
initial trajectory, or score equation is assumed. -/
structure Seed (d : ℝ) (C : Law) : Prop where
  alive : Alive C
  output : updateLaw (arm d C) ∈ Box
  room : Room (updateLaw (arm d C))
  residual : ‖movement C (warning (updateLaw (arm d C)))‖ ≤ 0.00000000005

def Screen (d : ℝ) : Prop :=
  ∀ P ∈ Box, ∀ Q ∈ Box, ∀ t ∈ Set.Ioo (0:ℝ) 1,
    LowBlock d (blend (warning P) (warning Q) t)

variable {d : ℝ} {P Q T C : Law}

theorem room_box (ht : T ∈ Box) (hr : Room T) (hp : SAT.Regular P) (hc : invMoment P ≤ 5)
    (he : ‖vector P - vector T‖ ≤ 0.000000026) : P ∈ Box := by
  refine ⟨?_,hp,hc⟩
  intro s hs
  obtain ⟨hs',h₁,h₂⟩ := hr s hs
  have hd : 0 ≤ (orbitScale:ℝ) := by exact_mod_cast (show 0 ≤ orbitScale by decide)
  have hu : |moment P s.1 - moment T s.1| ≤ 0.000000026 * √(s.1:ℝ) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hs'.ne'
    rw [hn,← vector_coord hp,← vector_coord ht.2.1,← coord_sub,coord,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (by
      rw [← Real.norm_eq_abs]
      exact (lp.norm_apply_le_norm (by norm_num) (vector P-vector T) _).trans he)
      (Real.sqrt_nonneg _)
  have hh := abs_le.mp hu
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith only [hh.1]) hd),
    (mul_le_mul_of_nonneg_left (by linarith only [hh.2]) hd).trans h₂⟩

theorem chart_bound (x : Space) : gridWeight.size x ≤ 0.656*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hg := gridWeight.size_high (fun i => (grid_span i).2) x
  linarith [sq_nonneg ‖x‖]

theorem square_bound (hp : P ∈ Box) (hq : Q ∈ Box) :
    ‖movement (warning P) (warning Q)‖ ≤ 1.312*gridWeight.size (vector Q-vector P) := by
  obtain ⟨v,hv,hc⟩ := divided hp.2.1 hq.2.1 grid_pos (grid_under hp) (grid_under hq)
  rw [hv]
  have hm : ‖gridWeight.mul v‖ ≤ 0.656*gridWeight.size v := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (gridWeight.size_nonneg _))
    linarith only [gridWeight.mul_cost (fun i => (grid_span i).2) v,sq_nonneg (gridWeight.size v)]
  linarith only [hm,hc]

theorem Screen.contract (hs : Screen d) (hd : d ∈ Band) (hp : P ∈ Box) (hq : Q ∈ Box) :
    gridWeight.size (vector (SAT.scalar d Q) - vector (SAT.scalar d P)) ≤
      0.925*gridWeight.size (vector Q-vector P) := by
  have hp' : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hr := grid_rating (alive_warning hp.2.1) (alive_warning hq.2.1)
    hp'.le (by linarith only [hd.2]) (hs P hp Q hq)
  simpa only [state,update_warning] using square_contract hp.2.1 hq.2.1 hp'
    (show (0:ℝ) ≤ 0.925 by norm_num) grid_pos (grid_under hp) (grid_under hq) hr

theorem Seed.center (hc : Seed d C) : updateLaw (arm d C) ∈ fixedBall (updateLaw (arm d C)) := by
  refine ⟨hc.output,?_⟩
  change gridWeight.size (_-_) ≤ _
  simp only [sub_self,Weight.size]
  rw [← sub_self (vector (updateLaw (arm d C))),Weight.mul_sub,sub_self,norm_zero]
  norm_num

theorem Seed.moves (hc : Seed d C) (hd : d ∈ Band) (hs : Screen d) :
    MapsTo (SAT.scalar d) (fixedBall (updateLaw (arm d C))) (fixedBall (updateLaw (arm d C))) := by
  let T := updateLaw (arm d C)
  have ht : T ∈ Box := hc.output
  have h₀ : 0 ≤ d := le_trans (by norm_num) hd.1
  have hh (Q : Law) (hq : Q ∈ Box) :
      ‖vector (SAT.scalar d Q) - vector T‖ ≤ 6.40018 * ‖movement C (warning Q)‖ := by
    have h := state_near hc.alive (alive_warning hq.2.1) h₀
    simp only [state,update_warning] at h
    exact h.trans (mul_le_mul_of_nonneg_right hd.2 (norm_nonneg _))
  intro P hp
  have hn : gridWeight.size (vector P-vector T) ≤ 0.000000003 := hp.2
  have hres : ‖spectrum (warning T) - spectrum C‖ ≤ 0.00000000005 := hc.residual
  constructor
  · obtain ⟨hreg,hinv⟩ := actual_cap hp.1 h₀ (by linarith only [hd.2])
    apply room_box ht hc.room hreg hinv
    have hmain := hh P hp.1
    have hv := square_bound ht hp.1
    simp only [movement] at hmain hv
    linarith only [hmain,hv,hres,hn,norm_sub_le_norm_sub_add_norm_sub
      (spectrum (warning P)) (spectrum (warning T)) (spectrum C)]
  · change gridWeight.size (vector (SAT.scalar d P)-vector T) ≤ _
    have hc₁ := hs.contract hd ht hp.1
    have hc₂ := (chart_bound _).trans
      (mul_le_mul_of_nonneg_left (hh T ht) (show (0:ℝ) ≤ 0.656 by norm_num))
    simp only [movement] at hc₂
    have hc₃ := gridWeight.size_add (vector (SAT.scalar d P) - vector (SAT.scalar d T))
      (vector (SAT.scalar d T) - vector T)
    rw [sub_add_sub_cancel] at hc₃
    linarith only [hc₁,hc₂,hc₃,hres,hn]

theorem selected_cell (hc : Seed d C) (hd : d ∈ Band) (hs : Screen d) :
    ∃ P ∈ fixedBall (updateLaw (arm d C)), SAT.scalar d P = P ∧
      ∀ Q ∈ Box, SAT.scalar d Q = Q → Q = P := by
  have hh : ∀ P ∈ Box, ∀ Q ∈ Box,
      gridWeight.size (vector (SAT.scalar d Q) - vector (SAT.scalar d P)) ≤
        0.925*gridWeight.size (vector Q-vector P) :=
    fun _ hp _ hq => hs.contract hd hp hq
  obtain ⟨P,hp,hf⟩ := cell_exists grid_pos (by norm_num : (0.925:ℝ) < 1)
    ⟨_,hc.center⟩ (hc.moves hd hs) hh
  exact ⟨P,hp,hf,fun _ hq hg => cell_unique grid_pos (by norm_num : (0.925:ℝ)<1)
    hh hq hp.1 hg hf⟩

#print axioms selected_cell
end Response.SATModel.Field
