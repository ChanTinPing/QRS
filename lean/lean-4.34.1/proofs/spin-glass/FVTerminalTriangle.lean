module

public import FVTerminal
@[expose] public section

/-!
# The three-cycle obstruction with a fixed uniform prior

The two free signs select the four frustrated patterns. We check the eight
configurations with integer arithmetic and transfer the result to the real
Hamiltonian, keeping the original finite product measure.
-/

namespace FVTerminal.Triangle
noncomputable section
open MeasureTheory SpinChain Real FiniteField

abbrev Tag := Bool × Bool

private def sgn (b : Bool) : ℤ := if b then 1 else -1

private def val (t : Tag) (e : Edge 3) : ℤ :=
  if e = (0,1) then sgn t.1 else if e = (0,2) then sgn t.2 else -sgn t.1*sgn t.2

private def intBond (x : Spin 3) (e : Edge 3) := sgn (x e.1) * sgn (x e.2)

private def E (t : Tag) (x : Spin 3) : ℤ :=
  ∑ e ∈ upper 3, val t e * intBond x e

private theorem table : ∀ t : Tag, (∀ x : Spin 3, E t x ≤ 1) ∧
    (Finset.univ.filter (fun x : Spin 3 => x 0 = true ∧ E t x = 1)).card = 3 ∧
    ∀ b : Bool, ∃ x : Spin 3, E t x = 1 ∧ intBond x (0,1) = sgn b := by
  decide

private def box (t : Tag) (e : Edge 3) : Set ℝ :=
  if e.1 < e.2 then {(val t e : ℝ)} else Set.univ

def pattern (t : Tag) : Set (Draw 3) := Set.pi Set.univ (box t)

def frustrated : Set (Draw 3) := ⋃ t, pattern t

private theorem measurable_box (t : Tag) (e : Edge 3) : MeasurableSet (box t e) := by
  unfold box
  split <;> simp

private theorem measurable_pattern (t : Tag) : MeasurableSet (pattern t) :=
  MeasurableSet.pi Set.countable_univ fun e _ => measurable_box t e

theorem measurable_frustrated : MeasurableSet frustrated := MeasurableSet.iUnion measurable_pattern

private theorem coord {t : Tag} {g : Draw 3} (hg : g ∈ pattern t) {e : Edge 3} (he : e.1 < e.2) :
    g e = (val t e : ℝ) := by
  have h := hg e (Set.mem_univ e)
  rwa [box,ite_eq_left he,Set.mem_singleton_iff] at h

private theorem disjoint : Pairwise (Function.onFun Disjoint pattern) := by
  intro t u h
  refine Set.disjoint_left.mpr (fun g hg hu => ?_)
  have ha := (coord hg (e := (0,1)) (by decide)).symm.trans (coord hu (e := (0,1)) (by decide))
  have hb := (coord hg (e := (0,2)) (by decide)).symm.trans (coord hu (e := (0,2)) (by decide))
  have hx : val t (0,1) = val u (0,1) := by exact_mod_cast ha
  have hy : val t (0,2) = val u (0,2) := by exact_mod_cast hb
  exact h ((by decide : ∀ t u : Tag, val t (0,1) = val u (0,1) →
    val t (0,2) = val u (0,2) → t = u) t u hx hy)

theorem probability (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hp : ν.real {1} = 1/2) (hm : ν.real {-1} = 1/2) :
    (iid ν (Edge 3)).real frustrated = 1/2 := by
  have h (t : Tag) : (iid ν (Edge 3)).real (pattern t) = 1/8 := by
    have hv (e : Edge 3) : ν.real (box t e) = if e.1 < e.2 then 1/2 else 1 := by
      have hs := (by decide : ∀ t : Tag, ∀ e : Edge 3, val t e = 1 ∨ val t e = -1) t e
      unfold box
      rcases hs with hs|hs <;> split <;> simp [hs,hp,hm]
    unfold iid pattern Measure.real
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    change ∏ e, ν.real (box t e) = _
    simp_rw [hv]
    rw [← Finset.prod_filter,Finset.prod_const]
    rw [show (Finset.univ.filter (fun e : Edge 3 => e.1 < e.2)).card = 3 by decide]
    norm_num
  unfold frustrated
  rw [measureReal_iUnion_fintype disjoint measurable_pattern]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Tag]

private theorem bond_eq (x : Spin 3) (e : Edge 3) : bond x e = (intBond x e : ℝ) := by
  have hh (i : Fin 3) : SpinChain.sign x i = (sgn (x i) : ℝ) := by
    rw [SpinChain.sign, dite_eq_left i.isLt]
    change (if x i then (1 : ℝ) else -1) = _
    unfold sgn
    split <;> norm_num
  rw [bond, hh, hh, intBond, Int.cast_mul]

private theorem energy_eq (σ : ℝ) {t : Tag} {g : Draw 3} (hg : g ∈ pattern t) (x : Spin 3) :
    energy true σ g x = (E t x : ℝ) := by
  unfold energy E upper
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  have hd := (by decide : ∀ e : Edge 3, e.1 < e.2 → dist true e = 1) e h
  rw [hd,Nat.cast_one,one_rpow,one_mul,coord hg h,Int.cast_mul,← bond_eq,bond,mul_assoc]

/-- Fixing the first spin positive gives a representative of each class
modulo simultaneous reversal. Exactly three of the four classes attain
the maximal energy. -/
theorem ties {g : Draw 3} (hg : g ∈ frustrated) (σ : ℝ) :
    g (0,1) * g (0,2) * g (1,2) = -1 ∧
    (∀ x, energy true σ g x ≤ 1) ∧
    (Finset.univ.filter (fun x : Spin 3 => x 0 = true ∧ energy true σ g x = 1)).card = 3 := by
  classical
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hg
  have he : val t (0,1) * val t (0,2) * val t (1,2) = -1 :=
    (by decide : ∀ u : Tag, val u (0,1) * val u (0,2) * val u (1,2) = -1) t
  refine ⟨?_,?_,?_⟩
  · rw [coord ht (e := (0,1)) (by decide),coord ht (e := (0,2)) (by decide),
      coord ht (e := (1,2)) (by decide)]
    exact_mod_cast he
  · intro x
    rw [energy_eq σ ht]
    exact_mod_cast (table t).1 x
  · simp only [energy_eq σ ht, Int.cast_eq_one]
    exact (table t).2.1

private theorem loss_pos (β σ : ℝ) (hb : 0 ≤ β) {g : Draw 3} (hg : g ∈ frustrated) :
    7/16 ≤ loss true β σ (fun _ => 1) (0,1) g := by
  let p := fun _ : Spin 3 => (1:ℝ)
  have hp : ∀ x, 0 ≤ p x := fun _ => zero_le_one
  have hn : ∑ x, p x ≠ 0 := (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
  let q := gibbs true β σ p g
  let m := corr true β σ p (0,1) g
  have htotal : ∑ x, q x = 1 := gibbs_total hp hn _
  have hZ : Covariance.norm p (energy true σ g) β ≤ 8 * exp β := by
    unfold Covariance.norm
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => exp β)
      (fun x _ => ?_)) ?_
    · rw [Covariance.ray, show p x = 1 from rfl,one_mul]
      exact exp_le_exp.mpr (mul_le_of_le_one_right hb ((ties hg σ).2.1 x))
    · norm_num [Spin]
  have hpair (b : Bool) : 1/4 ≤ 1 + (sgn b : ℝ) * m := by
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hg
    obtain ⟨x,hx,hb'⟩ := (table t).2.2 b
    have hx' : 1/8 ≤ q x := by
      unfold q gibbs Covariance.law
      rw [le_div_iff₀ (Covariance.norm_pos hp hn _ _),Covariance.ray,
        energy_eq σ ht,hx,Int.cast_one,mul_one,show p x = 1 from rfl,one_mul]
      linarith
    have hf : ∑ u, q u * (1 + (sgn b:ℝ) * bond u (0,1)) = 1 + (sgn b:ℝ) * m := by
      unfold m corr Covariance.mean
      simp only [mul_add,mul_one,Finset.sum_add_distrib,htotal,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
    rw [← hf]
    refine le_trans ?_ (Finset.single_le_sum (fun u _ => mul_nonneg (gibbs_nonneg hp g u) ?_)
      (Finset.mem_univ x))
    · rw [bond_eq,hb']
      cases b <;> norm_num [sgn] <;> linarith
    · have hu := abs_le.mp (bond_abs u ((0,1) : Edge 3)).le
      cases b <;> norm_num [sgn] <;> linarith
  have h₁ := hpair true
  have h₂ := hpair false
  norm_num [sgn] at h₁ h₂
  change 7/16 ≤ 1 - m^2
  nlinarith

theorem obstruction (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hp : ν.real {1} = 1/2) (hm : ν.real {-1} = 1/2)
    (β σ : ℝ) (hb : 0 ≤ β) :
    7/144 ≤ 1 - (∫ g, pair (Covariance.law (fun _ => 1) (energy true σ g) β)
      (fun w => overlap w ^ 2) ∂iid ν (Edge 3)) := by
  let p := fun _ : Spin 3 => (1:ℝ)
  have h₀ : ∀ x, 0 ≤ p x := fun _ => zero_le_one
  have hn : ∑ x, p x ≠ 0 := (Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty).ne'
  have h := identity (ν := ν) (per := true) (β := β) (σ := σ) h₀ hn (by decide : 0+3 ≤ 3)
  let P := iid ν (Edge 3)
  have hl : 7/32 ≤ ∫ g, loss true β σ p (0,1) g ∂P := by
    have he : (∫ g, frustrated.indicator (fun _ => (7/16:ℝ)) g ∂P) = 7/32 := by
      rw [integral_indicator measurable_frustrated,setIntegral_const,smul_eq_mul,
        show P.real frustrated = 1/2 from probability ν hp hm]
      norm_num
    rw [← he]
    refine integral_mono ((integrable_const _).indicator measurable_frustrated)
      (loss_int h₀ hn _) fun g => ?_
    by_cases hg : g ∈ frustrated
    · rw [Set.indicator_of_mem hg]
      exact loss_pos _ _ hb hg
    · rw [Set.indicator_of_notMem hg]
      exact (loss_range h₀ hn _ _).1
  have hu := Finset.single_le_sum (s := upper 3)
    (f := fun e => ∫ g, loss true β σ p (embed (offset (by decide : 0+3 ≤ 3)) e) g ∂P)
    (fun e _ => integral_nonneg fun _ => (loss_range h₀ hn _ _).1)
    (show ((0,1) : Edge 3) ∈ upper 3 by decide)
  rw [show embed (offset (by decide : 0+3 ≤ 3)) (0,1) = (0,1) by decide] at hu
  change 7/144 ≤ 1 - (∫ g, rawSq true β σ p 0 3 g ∂P)
  unfold P at *
  push_cast at h
  linarith

end
end FVTerminal.Triangle
