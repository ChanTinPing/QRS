module

public import ERMacroDiagonal
public import ERStarTransfer
@[expose] public section

/-! The two iterated limits can be proved with a fixed finite block.
All spatial tests and all entropy tolerances share one diagonal sequence. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} (hd : 0 < d)
    (H : ℕ → ℕ → ℕ)
    (P : ∀ l i, Stages (Z l) (B l) (H l i))
    (D : ∀ l i, (I d l i → Z l) → Probe.Law (MarkedSample (M d l i) k))

def rootTest (l i r : ℕ) :=
  avg (tensor (q hd l i)) (fun z => avg (D l i z)
    (fun s => risk (K:=fun _ => l) (d:=d) (i:=i) (H l i) r z s))

def WindowEstimate :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop,
    summed (tag hd l) (P l i) (N d l i) ≤ ε * host i

def Decay :=
  ∀ ε > 0, ∃ r : ℕ, ∀ᶠ l in atTop, ∀ᶠ i in atTop, rootTest hd H D l i r ≤ ε

def FixedCost :=
  ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop, cost (tag hd l) (P l i) (N d l i) ≤ ε * host i

theorem diagonal (F : ℕ → ℕ → ℝ)
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (est : ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ i in atTop, F l i ≤ ε * host i)
    (tail : Decay hd H D) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ Small d K (fun i => H (K i) i) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, F (K i) i ≤ ε * host i) ∧
      Tail hd K (fun i => D (K i) i) (fun _ _ => id) (fun i => H (K i) i) := by
  choose r decay using fun j => tail (precision j) (precision_pos j)
  let Test (j l i : ℕ) := B l ^ 2 ≤ host i ∧ (H l i:ℝ) ≤ (host i:ℝ)^a ∧
    F l i ≤ precision j * host i ∧
    rootTest hd H D l i (r j) ≤ precision j
  have ok (j) : ∀ᶠ l in atTop, ∀ᶠ i in atTop, Test j l i := by
    filter_upwards [reserve,est (precision j) (precision_pos j),decay j] with l h e t
    filter_upwards [eventually_ge_atTop (B l ^ 2),h,e,t] with i big hi ei ti
    exact ⟨by unfold host; omega,hi,ei,ti⟩
  obtain ⟨K,hK,pass⟩ := choose_blocks Test ok
  let holes i := H (K i) i
  have small : Small d K holes := reserve_small_of_blocks hd ha lt
    ((pass 0).mono fun _ e => e.2.1) ((pass 0).mono fun _ e => e.1)
  refine ⟨K,hK,small,?_,?_⟩
  · intro ε he
    obtain ⟨j,hj⟩ := precise he
    filter_upwards [pass j] with i e
    exact e.2.2.1.trans (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _))
  intro ε he
  obtain ⟨j,hj⟩ := precise he
  exact ⟨r j,(pass j).mono fun _ e => e.2.2.2.trans hj.le⟩

theorem raw_fixed [NeZero k]
    (proj : ∀ l i z, push (D l i z) (observe (H l i)) = P l i (N d l i) z)
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (est : WindowEstimate hd H P) (tail : Decay hd H D) : RawRepair k d := by
  obtain ⟨K,hK,small,e,u⟩ := diagonal hd H D
    (fun l i => summed (tag hd l) (P l i) (N d l i)) ha lt reserve est tail
  let S : Process K (fun i => H (K i) i) := fun i => P (K i) i
  exact raw_stages hd S hK small e (local_of_tail hd K (terminal d S)
    (fun i => D (K i) i) (fun _ _ => id) (fun i z => proj _ _ z) (sizes small).2.1 hK u)

theorem raw_fixed_cost [NeZero k]
    (proj : ∀ l i z, push (D l i z) (observe (H l i)) = P l i (N d l i) z)
    {a : ℝ} (ha : 1/2 ≤ a) (lt : a < 1)
    (reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (H l i:ℝ) ≤ (host i:ℝ)^a)
    (est : FixedCost hd H P) (tail : Decay hd H D) : RawRepair k d := by
  obtain ⟨K,hK,small,e,u⟩ := diagonal hd H D
    (fun l i => cost (tag hd l) (P l i) (N d l i)) ha lt reserve est tail
  let S : Process K (fun i => H (K i) i) := fun i => P (K i) i
  refine raw_local hd K (terminal d S) (sizes small).2.1 hK ?_ (sizes small).1
    (local_of_tail hd K (terminal d S) (fun i => D (K i) i) (fun _ _ => id)
      (fun i z => proj _ _ z) (sizes small).2.1 hK u)
  have lim : Tendsto (fun i => cost (tag hd (K i)) (S i) (N d (K i) i)/host i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [e (ε/2) (half_pos he)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (cost_nonneg _ _ _) (by positivity))]
    exact ((div_le_iff₀ (by exact_mod_cast NeZero.pos (host i) : 0 < (host i:ℝ))).mpr hi).trans_lt
      (half_lt_self he)
  exact lim

#print axioms raw_fixed
#print axioms raw_fixed_cost
end Response.ERLower.Macro
