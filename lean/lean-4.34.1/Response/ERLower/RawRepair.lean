module

public import Response.ERLower.PairDecode
public import Response.ER.Consequences
@[expose] public section

/-! A repair-producing law already on the raw endpoint word needs no
prescribed degree histogram or second-moment witness. -/
open Finset Real Filter Equiv Response.ER Response.ER.Probe Response.ER.Profile Response.Regular
open scoped Classical Topology BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph

theorem rare_readout_of_flat {X : Type} [Fintype X] [Nonempty X] (q : Probe.Law X) (F : X → ℝ)
    (hF : ∀ x,F x=0 ∨ F x=1) {s : ℝ} (hs : 0≤s)
    (hprofit : log 2 + flatCost q < (s/2)*avg q F) :
    exp (-s)≤avg (uniform X) F := by
  by_contra hn
  have hp : 0≤avg (uniform X) F := Probe.nonneg _ (fun x => (hF x).elim
    (fun e => e.symm ▸ le_rfl) (fun e => e.symm ▸ zero_le_one))
  have hExp (x : X) : exp ((s/2)*F x) = 1+(exp (s/2)-1)*F x := by
    rcases hF x with h|h <;> rw [h] <;> simp
  have hBound : avg (uniform X) (fun x => exp ((s/2)*F x)) ≤ exp (log 2) := by
    simp_rw [hExp]
    rw [Probe.add,avg_const,Probe.scale,exp_log (by norm_num : (0:ℝ)<2)]
    have H := mul_le_mul_of_nonneg_left (le_of_not_ge hn) (exp_pos (s/2)).le
    rw [← exp_add,show s/2+ -s = -(s/2) by ring] at H
    have H₁ : exp (-(s/2))≤1 := exp_le_one_iff.mpr (by linarith)
    nlinarith only [H,H₁,hp]
  have g := flat_gibbs q (fun x => (s/2)*F x) hBound
  rw [Probe.scale] at g
  linarith only [g,hprofit]

def RawRepair (k : ℕ) (d : ℝ) :=
  ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)],
    ∃ (m r : ℕ) (q : Probe.Law (PairWord (Fin n) m)),
      |(m:ℝ)-d/2*n|≤η*n ∧ (r:ℝ)≤η*n ∧
      flatCost q≤η*n ∧ 1/2≤avg q (possible k r)

theorem RawRepair.rare {k : ℕ} {d t : ℝ} (ht : 0≤t) (hd : t<d)
    (h : RawRepair k d) :
    Delay.Rare k t := by
  refine ⟨d/2+1,(t+d)/4,by linarith,by linarith,?_⟩
  intro ε δ he hδ
  let η := min (min ε 1) (min ((d-t)/4) (δ/8))
  have hη : 0<η := by have := sub_pos.mpr hd; unfold η; positivity
  have hl := min_le_left (min ε 1) (min ((d-t)/4) (δ/8))
  have hr := min_le_right (min ε 1) (min ((d-t)/4) (δ/8))
  have h₁ : η≤ε := hl.trans (min_le_left _ _)
  have h₂ : η≤1 := hl.trans (min_le_right _ _)
  have h₃ : η≤(d-t)/4 := hr.trans (min_le_left _ _)
  have h₄ : η≤δ/8 := hr.trans (min_le_right _ _)
  have hN : ∀ᶠ n : ℕ in atTop, log 2 / (δ/16) ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h η hη,hN,eventually_ge_atTop 1] with n hn hsize hn0
  intro inst
  obtain ⟨m,r,q,hm,hR,hcost,hprob⟩ := hn
  obtain ⟨hL,hU⟩ := abs_le.mp hm
  refine ⟨m,r,?_,?_,hR.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),?_⟩
  · linarith only [hL,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)]
  · linarith only [hU,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]
  have hD : 0<δ*(n:ℝ) := by positivity
  have hsc : log 2 + flatCost q < (δ*(n:ℝ)/2)*avg q (possible k r) := by
    have hp := mul_le_mul_of_nonneg_left hprob (show 0≤δ*(n:ℝ)/2 by positivity)
    have hsz := (div_le_iff₀ (by positivity : 0<δ/16)).mp hsize
    have h4 := mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg n)
    nlinarith only [hp,hsz,h4,hcost,hD]
  have hc := rare_readout_of_flat q (possible k r) (fun w => by
    unfold possible
    split <;> tauto) hD.le hsc
  have he : avg (iid (uniform (Fin n)) (Slots m)) (possible k r) =
      avg (uniform (PairWord (Fin n) m)) (possible k r) := by
    unfold avg
    congr 1
    funext w
    rw [iid_flat]
    rfl
  rw [← he] at hc
  exact hc.trans raw_support

theorem sides_of_raw_repair {k : ℕ} (hk : 10000≤k) (hl : 128≤log k)
    (h : ∀ d ∈ Set.Icc (left k) (right k),0<score k d → RawRepair k d) :
    strictSides k (threshold k) := by
  intro t ht
  refine ⟨fun hlt => ?_,above_threshold (by omega)⟩
  obtain ⟨hx,h0,_⟩ := variational_zero hk hl
  obtain ⟨d,h₁,h₂⟩ := exists_between (max_lt hx.1 hlt)
  have hd : d ∈ Set.Icc (left k) (right k) :=
    ⟨(max_lt_iff.mp h₁).1.le,(h₂.trans hx.2).le⟩
  have hp : 0<score k d := h0 ▸ score_decreases hk hd (Set.Ioo_subset_Icc_self hx) h₂
  exact Delay.binomial (by omega) ht ((h d hd hp).rare ht (max_lt_iff.mp h₁).2)

theorem consequences_of_raw_repair
    (h : ∀ᶠ k : ℕ in atTop, ∀ d ∈ Set.Icc (left k) (right k),0<score k d → RawRepair k d) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop,fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k,location d k) := by
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H : largeColourThreshold := by
    filter_upwards [h,eventually_ge_atTop 10000,hl.eventually (eventually_ge_atTop 128)]
      with k hc hk hh
    exact sides_of_raw_repair hk hh hc
  exact ⟨H,fixed_transfer H,one_or_two H⟩

end Response.ERLower

#print axioms Response.ERLower.rare_readout_of_flat
#print axioms Response.ERLower.consequences_of_raw_repair
