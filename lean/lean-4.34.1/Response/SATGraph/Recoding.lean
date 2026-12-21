module

public import Response.SATGraph.Deviation
public import Response.SATGraph.ShapeLimit
public import Response.SATGraph.Density
@[expose] public section

/-!
# From planted slot permutations to planted formulas

Only the limiting counts of individual finite signed degree types are
required. The limiting *first moment* equals the limiting socket density;
this rules out an undetected contribution at large degrees. All bounds
use the entropy of the observed permutation, never its hidden colouring.
-/

open scoped Classical Topology
open Filter Finset Equiv Real Response.SATModel Response.Regular Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

section Finite
variable {n m : ℕ} [NeZero n]

def kept (v : Inventory n m) (a : Shape) :=
  avg (uniform (Inventory n m)) (fun w =>
    (min (histogram (shape v) a) (histogram (shape w) a):ℝ)) / n

def editRate (v : Inventory n m) :=
  avg (uniform (Inventory n m)) (fun w => (lost v w:ℝ)) / n

theorem kept_le (v : Inventory n m) (a : Shape) :
    kept v a ≤ (histogram (shape v) a:ℝ)/n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Probe.mono (uniform _) (fun w : Inventory n m =>
    min_le_left (histogram (shape v) a:ℝ) (histogram (shape w) a:ℝ))).trans_eq (avg_const _ _)

theorem kept_ge (v : Inventory n m) (a : Shape) :
    min ((histogram (shape v) a:ℝ)/n) (shapeMass n m a) -
      deviation n m a / n ≤ kept v a := by
  let p := uniform (Inventory n m)
  let x : ℝ := histogram (shape v) a
  let y := (n:ℝ) * shapeMass n m a
  let f := fun w : Inventory n m => (histogram (shape w) a:ℝ)
  have h (w : Inventory n m) : min x y ≤ min x (f w) + |f w - y| := by
    rw [min_add]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((min_le_right _ _).trans (by linarith [neg_le_abs (f w - y)]))
  have ht := Probe.mono p h
  rw [avg_const,Probe.add] at ht
  apply sub_le_iff_le_add.mpr
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hb := div_le_div_of_nonneg_right ht hp.le
  rw [add_div,← min_div_div_right hp.le,show y / n = shapeMass n m a from
    mul_div_cancel_left₀ _ hp.ne'] at hb
  exact hb

theorem edit_within (v : Inventory n m) (T : Finset Shape) :
    editRate v + ∑ a ∈ T, (degree a:ℝ)*kept v a ≤ 3*((m:ℝ)/n) := by
  let p := uniform (Inventory n m)
  have h (w : Inventory n m) : (lost v w:ℝ) + ∑ a ∈ T, (degree a:ℝ) *
      min (histogram (shape v) a:ℝ) (histogram (shape w) a:ℝ) ≤ 3*m := by
    exact_mod_cast slot_overlap v w T
  have he := Probe.mono p h
  simp only [Probe.add,Probe.avg_sum,Probe.scale,avg_const] at he
  unfold editRate kept
  simp only [← mul_div_assoc,← sum_div,← add_div]
  exact (div_le_div_of_nonneg_right he (Nat.cast_nonneg n)).trans_eq (by ring)

end Finite

variable {N M : ℕ → ℕ} [∀ i, NeZero (N i)] {α : ℝ}

theorem deviation_limit (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α)) (a : Shape) :
    Tendsto (fun i => deviation (N i) (M i) a / N i) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have ht := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := (3:ℝ))).mul hM).div_const 8)
  have he := ((tendsto_const_nhds (x := (4:ℝ))).mul ht).div_atTop
    (Real.tendsto_sqrt_atTop.comp hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_
    (fun i => count_deviation (N i) (M i) a)
  exact fun _ => div_nonneg (Probe.nonneg _ (fun _ => abs_nonneg _)) (Nat.cast_nonneg _)

def Conforms (v : ∀ i, Inventory (N i) (M i)) (α : ℝ) : Prop :=
  ∀ a : Shape, Tendsto (fun i => (histogram (shape (v i)) a:ℝ)/N i)
    atTop (𝓝 (shapeLaw α a))

theorem kept_limit (hα : 0 < α) (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α))
    {v : ∀ i, Inventory (N i) (M i)} (hv : Conforms v α) (a : Shape) :
    Tendsto (fun i => kept (v i) a) atTop (𝓝 (shapeLaw α a)) := by
  have hh := ((hv a).min (occupancy_limit hα hN hM a)).sub (deviation_limit hN hM a)
  rw [min_self,sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh (hv a)
    (fun i => kept_ge (v i) a) (fun i => kept_le (v i) a)

theorem edit_limit (hα : 0 < α) (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α))
    {v : ∀ i, Inventory (N i) (M i)} (hv : Conforms v α) :
    Tendsto (fun i => editRate (v i)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le
      (div_nonneg (Probe.nonneg _ (fun _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨T,hT⟩ := ((socket_total hα.le).eventually
      (lt_mem_nhds (sub_lt_self (3*α) hb))).exists
    have hlim := tendsto_finsetSum T fun a _ =>
      (tendsto_const_nhds (x := (degree a:ℝ))).mul (kept_limit hα hN hM hv a)
    have h := ((tendsto_const_nhds (x := (3:ℝ))).mul hM).sub hlim
    have hu : 3*α - ∑ a ∈ T, (degree a:ℝ) * shapeLaw α a < b :=
      sub_lt_comm.mp hT
    filter_upwards [h.eventually (gt_mem_nhds hu)] with i hi
    exact lt_of_le_of_lt (le_sub_iff_add_le.mpr (edit_within (v i) T)) hi

/-- The diagonal handed over by the observed-graph argument. Each list
of variable slots is fixed; only its ordering into clauses is random.
No convergence rate and no convergence of growing sets of types is assumed. -/
structure PermPlanting (b Ψ : ℝ) where
  N : ℕ → ℕ
  M : ℕ → ℕ
  positive : ∀ i, 0 < N i
  v : ∀ i, Inventory (N i) (M i)
  q : ∀ i, Probe.Law (OrderingOf (M i))
  rate : ℕ → ℝ
  growing : Tendsto N atTop atTop
  density : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 b)
  types : Conforms v b
  soft : Tendsto (fun i => avg (q i) (fun e => (opt (assemble (v i) e):ℝ))/N i)
    atTop (𝓝 0)
  entropy : ∀ᶠ i in atTop, flatCost (q i)/N i ≤ rate i
  price : Tendsto rate atTop (𝓝 Ψ)

variable {Ψ : ℝ}

/-- The only positive-density restriction is for identifying signed types.
An open matching can first be completed with the same random kernel. -/
def PermPlanting.recode (W : PermPlanting α Ψ) (hα : 0 < α) : Planting α Ψ := by
  letI : ∀ i, NeZero (W.N i) := fun i => ⟨(W.positive i).ne'⟩
  refine ⟨W.N,W.M,(fun i => mix (W.q i) (decoder (reorderTo (W.v i)))),
    W.rate,W.growing,W.density,?_,?_,W.price⟩
  · have h := W.soft.add (edit_limit hα W.growing W.density W.types)
    rw [add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact fun i => div_nonneg (Probe.nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    intro i
    have hd := decode_loss (W.q i) (W.v i) (reorderTo (W.v i)) (renameTo (W.v i))
    have hd' := div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (W.N i))
    rw [add_div] at hd'
    exact hd'
  · filter_upwards [W.entropy] with i hi
    exact (div_le_div_of_nonneg_right (decode_cost _ _) (Nat.cast_nonneg _)).trans hi

theorem PermPlanting.graph_bound (W : PermPlanting α Ψ) (hα : 0 < α) :
    minDensity α ≤ √(α * Ψ / 2) :=
  (W.recode hα).graph_bound hα.le

end Response.SATGraph
