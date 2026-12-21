module

public import Response.SATGraph.OpenFormula
public import Response.SATGraph.Shannon
@[expose] public section

/-!
# Averaging public profiles before returning to the genuine formula

A single profile need not be selected to be simultaneously good for
entropy, local repair and frequencies. Do all rewiring conditionally,
then forget the public profile. The reference law is common to all
profiles after decoding, so ordinary convexity pays the mean KL cost.
At each nonzero signed degree we need only the expected *shortfall*.
-/

open scoped Classical Topology
open Filter Finset Real Response.ER Response.ER.Probe Response.SATModel Response.Regular
noncomputable section
namespace Response.SATGraph

variable {X : Type} [Fintype X] {n m h : ℕ}

def shortShape (α : ℝ) (v : Inventory n m) (a : Shape) :=
  max 0 (shapeLaw α a - (histogram (shape v) a:ℝ)/n)

def publicLoss (v : X → Inventory n m) (q : Probe.Law X)
    (Q : X → Probe.Law (OpenGraph (Ports m) h)) :=
  avg q fun x => avg (Q x) fun g => (openOpt (v x) g:ℝ)

section Nonzero
variable [NeZero n] (v : X → Inventory n m) (q : Probe.Law X)
    (Q : X → Probe.Law (OpenGraph (Ports m) h))

def redraw := mix q fun x => mix (mix (Q x) completion) (decoder (reorderTo (v x)))

theorem redraw_cost :
    flatCost (redraw v q Q) ≤ avg q (fun x => flatCost (Q x)) := by
  let K := fun x => mix (mix (Q x) completion) (decoder (reorderTo (v x)))
  have he : flatCost (mix q K) ≤ avg q (fun x => flatCost (K x)) := by
    unfold flatCost
    rw [avg_sub,avg_const]
    exact sub_le_sub_left (entropy_mix q K) _
  apply he.trans
  apply Probe.mono
  intro x
  let : Nonempty (OpenGraph (Ports m) h) := law_nonempty (Q x)
  exact (decode_cost _ _).trans (complete_cost _)

theorem redraw_loss :
    avg (redraw v q Q) (fun F => (opt F:ℝ))/n ≤
      publicLoss v q Q/n + (h:ℝ)/n + avg q (fun x => editRate (v x)) := by
  let L := fun x => avg (Q x) fun g => (openOpt (v x) g:ℝ)
  let C := fun x => avg (uniform (Inventory n m)) (fun z => (lost (v x) z:ℝ))
  let F := fun x => mix (mix (Q x) completion) (decoder (reorderTo (v x)))
  have he (x : X) : avg (F x) (fun U => (opt U:ℝ)) ≤ L x + h + C x := by
    have hd := decode_loss (mix (Q x) completion) (v x) (reorderTo (v x)) (renameTo (v x))
    exact hd.trans (add_le_add (complete_opt (v x) (Q x)) le_rfl)
  have hb := Probe.mono q he
  rw [← avg_mix,Probe.add,Probe.add,avg_const] at hb
  apply (div_le_div_of_nonneg_right hb (Nat.cast_nonneg n)).trans_eq
  rw [add_div,add_div]
  congr 1
  simp only [avg,editRate,C,sum_div,mul_div_assoc]

theorem keep_lower (a : Shape) (α : ℝ) :
    shapeLaw α a - avg q (fun x => shortShape α (v x) a) -
      |shapeMass n m a - shapeLaw α a| - deviation n m a / n ≤
    avg q (fun x => kept (v x) a) := by
  have h₁ (x : X) :
      shapeLaw α a - shortShape α (v x) a - |shapeMass n m a - shapeLaw α a| -
        deviation n m a / n ≤ kept (v x) a := by
    apply le_trans _ (kept_ge (v x) a)
    refine sub_le_sub ?_ le_rfl
    unfold shortShape
    refine le_min ?_ ?_
    · linarith [le_max_right (0:ℝ) (shapeLaw α a - (histogram (shape (v x)) a:ℝ)/n),
        abs_nonneg (shapeMass n m a - shapeLaw α a)]
    · linarith [le_max_left (0:ℝ) (shapeLaw α a - (histogram (shape (v x)) a:ℝ)/n),
        neg_le_abs (shapeMass n m a - shapeLaw α a)]
  have h₂ := Probe.mono q h₁
  simpa only [SATGraph.avg_sub,avg_const] using h₂

end Nonzero

variable {α : ℝ} {N M : ℕ → ℕ} [∀ i, NeZero (N i)]
    {Z : ℕ → Type} [∀ i, Fintype (Z i)]

def Meets (α : ℝ) (v : ∀ i, Z i → Inventory (N i) (M i))
    (q : ∀ i, Probe.Law (Z i)) : Prop :=
  ∀ a : Shape, 0 < degree a →
    Tendsto (fun i => avg (q i) fun x => shortShape α (v i x) a) atTop (𝓝 0)

theorem edits_on_average (hα : 0 < α) (hN : Tendsto N atTop atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α))
    {v : ∀ i, Z i → Inventory (N i) (M i)} {q : ∀ i, Probe.Law (Z i)} (h : Meets α v q) :
    Tendsto (fun i => avg (q i) fun x => editRate (v i x)) atTop (𝓝 0) := by
  let L (i : ℕ) (a : Shape) := shapeLaw α a - avg (q i) (fun x => shortShape α (v i x) a) -
    |shapeMass (N i) (M i) a - shapeLaw α a| - deviation (N i) (M i) a / N i
  have h₁ (a : Shape) :
      Tendsto (fun i => (degree a:ℝ)*L i a) atTop (𝓝 (degree a * shapeLaw α a)) := by
    by_cases e : degree a = 0
    · simp [e]
    have ha := ((occupancy_limit hα hN hM a).sub (tendsto_const_nhds (x:=shapeLaw α a))).abs
    have hb := (((tendsto_const_nhds (x:=shapeLaw α a)).sub (h a (Nat.pos_of_ne_zero e))).sub
      ha).sub (deviation_limit hN hM a)
    simp only [sub_self,abs_zero,sub_zero] at hb
    exact (tendsto_const_nhds (x:=(degree a:ℝ))).mul hb
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (Probe.nonneg _ fun _ =>
      div_nonneg (Probe.nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨T,hT⟩ := ((socket_total hα.le).eventually
      (lt_mem_nhds (sub_lt_self (3*α) hb))).exists
    have hlim := tendsto_finsetSum T fun a _ => h₁ a
    have hu : 3*α - ∑ a ∈ T, (degree a:ℝ) * shapeLaw α a < b := sub_lt_comm.mp hT
    have hs := ((tendsto_const_nhds (x := (3:ℝ))).mul hM).sub hlim
    filter_upwards [hs.eventually (gt_mem_nhds hu)] with i hi
    have hcut := Probe.mono (q i) (fun x => edit_within (v i x) T)
    simp only [Probe.add,Probe.avg_sum,Probe.scale,avg_const] at hcut
    apply lt_of_le_of_lt _ hi
    apply le_sub_iff_add_le.mpr
    refine le_trans (add_le_add le_rfl (sum_le_sum (fun a _ => ?_))) hcut
    exact mul_le_mul_of_nonneg_left (keep_lower (v i) (q i) a α) (Nat.cast_nonneg _)

/-- The inventories and graph laws vary with public labels. Only mean
costs and one-symbol frequency shortfalls enter the diagonal witness. -/
structure Portfolio (α Ψ : ℝ) (Z : ℕ → Type) [∀ i, Fintype (Z i)] where
  N : ℕ → ℕ
  M : ℕ → ℕ
  H : ℕ → ℕ
  positive : ∀ i, 0 < N i
  v : ∀ i, Z i → Inventory (N i) (M i)
  q : ∀ i, Probe.Law (Z i)
  Q : ∀ i, Z i → Probe.Law (OpenGraph (Ports (M i)) (H i))
  rate : ℕ → ℝ
  growing : Tendsto N atTop atTop
  density : Tendsto (fun i => (M i:ℝ)/N i) atTop (𝓝 α)
  holes : Tendsto (fun i => (H i:ℝ)/N i) atTop (𝓝 0)
  profiles : Meets α v q
  soft : Tendsto (fun i => publicLoss (v i) (q i) (Q i)/N i) atTop (𝓝 0)
  entropy : ∀ᶠ i in atTop, avg (q i) (fun x => flatCost (Q i x))/N i ≤ rate i
  price : Tendsto rate atTop (𝓝 Ψ)

variable {Ψ : ℝ}

def Portfolio.decode (P : Portfolio α Ψ Z) (ha : 0 < α) : Planting α Ψ := by
  letI : ∀ i, NeZero (P.N i) := fun i => ⟨(P.positive i).ne'⟩
  refine ⟨P.N,P.M,(fun i => redraw (P.v i) (P.q i) (P.Q i)),P.rate,
    P.growing,P.density,?_,?_,P.price⟩
  · have h := (P.soft.add P.holes).add (edits_on_average ha P.growing P.density P.profiles)
    simp only [zero_add] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => div_nonneg (Probe.nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun i => redraw_loss (P.v i) (P.q i) (P.Q i))
  · filter_upwards [P.entropy] with i hi
    exact (div_le_div_of_nonneg_right (redraw_cost (P.v i) (P.q i) (P.Q i))
      (Nat.cast_nonneg _)).trans hi

theorem Portfolio.graph_bound (P : Portfolio α Ψ Z) (ha : 0 < α) :
    minDensity α ≤ √(α * Ψ / 2) :=
  (P.decode ha).graph_bound ha.le

end Response.SATGraph
