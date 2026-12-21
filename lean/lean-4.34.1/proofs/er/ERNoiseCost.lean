module

public import ERNoiseScale
public import ERPublicScale
@[expose] public section

/-! A single deterministic, vanishing charge for all additions in
the late window. Its constants may depend on the fixed cutoff. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {l n m i : ℕ}

def noiseCost (d : ℝ) (A : Type) [Fintype A] (l i : ℕ) :=
  (8*(Fintype.card A:ℝ)*B l)*((clipScale i)⁻¹)^2 +
    4*((2*B l:ℕ):ℝ)^2*(clipScale i)⁻¹ + 8*d^2*((host i:ℝ)^3 * lossTail A i)

theorem noiseCost_limit (d : ℝ) (A : Type) [Fintype A] (l : ℕ) :
    Tendsto (noiseCost d A l) atTop (𝓝 0) := by
  have inv : Tendsto (fun i => (clipScale i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp clip_top
  unfold noiseCost
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    ((((inv.pow 2).const_mul (8*(Fintype.card A:ℝ)*B l)).add
      (inv.const_mul (4*((2*B l:ℕ):ℝ)^2))).add ((loss_rapid A 3).const_mul (8*d^2)))

theorem noise_first (A : Type) [Fintype A] (lo : start (B l) (earlyPairs l i) ≤ n)
    (one : 1 ≤ clipScale i) :
    4*clipScale i*((Fintype.card A:ℝ)*(radius i/((n:ℝ)+1))) ≤
      (8*(Fintype.card A:ℝ)*B l)*((clipScale i)⁻¹)^2 := by
  have hc : 0 < clipScale i := by linarith
  have ct : clipScale i ^ 3 = (host i:ℝ)^(3/20:ℝ) := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have eq : clipScale i * tolerance i = 2*((clipScale i)⁻¹)^2 := by
    rw [tolerance,← ct]
    field_simp
  have len := suffix_size lo
  have h : (hiddenPairs l i:ℝ) ≤ ((n:ℝ)+1)*B l := by
    have le : hiddenPairs l i ≤ (n+1)*B l := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast le
  have bound : radius i/((n:ℝ)+1) ≤ (B l:ℝ)*tolerance i := by
    rw [div_le_iff₀ (by positivity)]
    exact (tolerance_bound l i).trans
      ((mul_le_mul_of_nonneg_right h (tol_pos i)).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))) (by positivity : 0 ≤ 4*clipScale i)).trans_eq ?_
  linear_combination 4*(Fintype.card A:ℝ)*B l * eq

theorem noise_last (hd : 0 < d) (A : Type) [Fintype A] (hi : n ≤ N d l i)
    (one : 1 ≤ clipScale i) (rare : exposure A l n m (radius i) ≤ lossTail A i) :
    2 * exposure A l n m (radius i) * ((Fintype.card (Slots (n*B l)):ℝ)^2*clipScale i) ≤
      8*d^2*((host i:ℝ)^3 * lossTail A i) := by
  have pos : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have size := (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have max : ((n*B l:ℕ):ℝ) ≤ d * host i := by
    have le : n*B l ≤ M d l i := Nat.mul_le_mul_right _ hi
    exact (Nat.cast_le.mpr le).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (M d l i)])
  have hcard : (Fintype.card (Slots (n*B l)):ℝ) ≤ d * host i * 2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right max (by norm_num)
  have hclip : clipScale i ≤ (host i:ℝ) := (le_self_pow₀ one (by decide)).trans_eq (clip_pow i)
  have htail : 0 ≤ lossTail A i := by unfold lossTail; positivity
  have hc : 0 < clipScale i := by linarith
  calc
    _ ≤ 2 * lossTail A i * ((d * host i * 2)^2 * host i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left rare (by norm_num))
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 2) hclip
          hc.le (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

#print axioms noiseCost_limit
end Response.ERLower.Macro
