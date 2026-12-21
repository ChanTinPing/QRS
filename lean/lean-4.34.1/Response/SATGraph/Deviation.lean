module

public import Response.SATGraph.Occupancy
@[expose] public section

/-!
# Absolute error for signed type counts

One change of a literal can affect at most two variable types. We only
need the first absolute moment of the deviations for each fixed type,
so there is no union bound over a growing set of types.
-/

open scoped Classical Topology
open Filter Finset Equiv Real Response.SATModel Response.Regular Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

section Center
variable {X : Type} [Fintype X] [Nonempty X] {k : ℕ}
    {f : (Fin k → X) → ℝ} {t : ℝ}

theorem center_exp (hf : Osc f) (ht : 0 ≤ t) :
    avg (uniform _) (fun x => exp (t * (f x - avg (uniform _) f))) ≤
      exp ((k:ℝ)*t^2/8) := by
  simp only [mul_sub,exp_sub,div_eq_mul_inv, Probe.scale_right]
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add,add_comm]
  exact product_pressure f hf ht

theorem abs_mean (hf : Osc f) (ht : 0 ≤ t) :
    t * avg (uniform _) (fun x => |f x - avg (uniform _) f|) ≤
      2 * exp ((k:ℝ)*t^2/8) := by
  have hne : Osc (fun x => -1 * f x) := by
    intro i x y e
    linarith [hf i y x (fun j h => (e j h).symm)]
  let a := avg (uniform _) f
  have he (x) : t * |f x - a| ≤
      exp (t*(f x - a)) + exp (t*((-1)*f x - (-1)*a)) := by
    rcases le_total 0 (f x - a) with h|h
    · rw [abs_of_nonneg h]
      linarith [add_one_le_exp (t*(f x - a)),exp_pos (t*((-1)*f x - (-1)*a))]
    · rw [abs_of_nonpos h]
      linarith [add_one_le_exp (t*((-1)*f x - (-1)*a)),exp_pos (t*(f x - a))]
  have hl := Probe.mono (uniform _) he
  have hu := center_exp hne ht
  rw [Probe.scale] at hu
  rw [Probe.scale, Probe.add] at hl
  rw [two_mul]
  exact hl.trans (add_le_add (center_exp hf ht) hu)

theorem abs_mean_all {I : Type} [Fintype I] [DecidableEq I] {g : (I → X) → ℝ}
    (hg : ∀ (i : I) x y, (∀ j, j ≠ i → x j = y j) → g x ≤ g y + 1) (ht : 0 ≤ t) :
    t * avg (uniform _) (fun x => |g x - avg (uniform _) g|) ≤
      2 * exp ((Fintype.card I:ℝ)*t^2/8) := by
  let e := Fintype.equivFin I
  let E := e.symm.arrowCongr (Equiv.refl X)
  have hv (f : (I → X) → ℝ) :
      avg (uniform _) (fun x => f (E x)) = avg (uniform _) f := by
    unfold avg
    rw [← Equiv.sum_comp E]
    simp only [uniform,Fintype.card_congr E]
  have ho : Osc (fun x => g (E x)) := by
    intro i x y h
    refine hg (e.symm i) _ _ fun j hj => ?_
    exact h (e j) (fun he => hj (e.eq_symm_apply.mpr he))
  have h := abs_mean ho ht
  rw [hv g,hv (fun x => |g x - avg (uniform _) g|)] at h
  exact h

end Center

variable {n m : ℕ}

theorem count_change (a : Shape) (k : Ports m) (v w : Inventory n m)
    (h : ∀ j, j ≠ k → v j = w j) :
    histogram (shape v) a ≤ histogram (shape w) a + 2 := by
  have he (i : Fin n) (hv : i ≠ (v k).1) (hw : i ≠ (w k).1) : shape v i = shape w i := by
    funext b
    simp only [shape,Profile.hist_sum]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = k
    · subst j
      simp [Prod.ext_iff,Ne.symm hv,Ne.symm hw]
    · rw [h j hj]
  let T (x : Inventory n m) := univ.filter fun i => shape x i = a
  have hs : T v ⊆ insert (v k).1 (insert (w k).1 (T w)) := by
    intro i hi
    simp only [T,mem_insert,mem_filter,mem_univ,true_and] at hi ⊢
    by_cases hv : i = (v k).1
    · exact .inl hv
    by_cases hw : i = (w k).1
    · exact .inr (.inl hw)
    exact .inr (.inr ((he i hv hw).symm.trans hi))
  simp only [histogram,Fintype.card_subtype]
  exact (card_le_card hs).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))

def deviation (n m : ℕ) [NeZero n] (a : Shape) :=
  avg (uniform (Inventory n m))
    (fun w => |(histogram (shape w) a:ℝ) - n * shapeMass n m a|)

theorem count_deviation (n m : ℕ) [NeZero n] (a : Shape) :
    deviation n m a / n ≤ 4 * exp (3*((m:ℝ)/n) / 8) / √(n:ℝ) := by
  let t := 1 / √(n:ℝ)
  let f (x : Inventory n m) := (histogram (shape x) a : ℝ)
  have hf (k : Ports m) (x y : Inventory n m) (h : ∀ j, j ≠ k → x j = y j) :
      (1/2:ℝ) * f x ≤ (1/2:ℝ) * f y + 1 := by
    have hx := (show f x ≤ f y + 2 by unfold f; exact_mod_cast count_change a k x y h)
    linarith
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : 0 ≤ t := by unfold t; positivity
  have hh := abs_mean_all (g := fun x => 1/2*f x) hf ht
  have hc : Fintype.card (Ports m) = 3*m := by simp [Ports,Nat.mul_comm]
  have ht' : t^2 = 1/(n:ℝ) := by
    rw [show t = _ from rfl,div_pow,Real.sq_sqrt hp.le,one_pow]
  have h' (x : Inventory n m) : |(1:ℝ)/2*f x - 1/2*(n*shapeMass n m a)| =
      1/2 * |f x - n*shapeMass n m a| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hm : avg (uniform (Inventory n m)) f = n * shapeMass n m a := count_mean a
  rw [hc,ht',show (↑(3*m):ℝ)*(1/(n:ℝ))/8 = 3*((m:ℝ)/n)/8 by push_cast;ring] at hh
  simp only [Probe.scale,hm,h'] at hh
  change t * (1/2 * deviation n m a) ≤ _ at hh
  rw [div_le_div_iff₀ hp (by positivity)]
  calc
    deviation n m a * √(n:ℝ) = 2 * (t * (1/2 * deviation n m a)) * n := by
      unfold t
      field_simp
      rw [sq_sqrt hp.le]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

end Response.SATGraph
