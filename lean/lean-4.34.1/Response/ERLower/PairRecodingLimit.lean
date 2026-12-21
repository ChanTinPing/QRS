module

public import Response.ERLower.PairAlign
public import Response.ERLower.RawRepair
public import Response.ERLower.HeadMoments
@[expose] public section

/-! Expected per-degree shortfalls are enough for the ER repair rate.
No simultaneous good degree table is chosen. -/
open Finset Real Filter Equiv Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical BigOperators Topology
noncomputable section
namespace Response.ERLower

def pairFrequency {n m : ℕ} (v : PairWord (Fin n) m) (a : ℕ) :=
  (histogram (pairDegree v) a:ℝ)/n

def pairEditRate {n m : ℕ} [Nonempty (Fin n)] (v : PairWord (Fin n) m) :=
  avg (uniform (PairWord (Fin n) m)) (fun b => (pairLoss v b:ℝ)/n)

def degreeShort {n m : ℕ} (p : ℕ → ℝ) (v : PairWord (Fin n) m) (a : ℕ) :=
  max 0 (p a-pairFrequency v a)

theorem pair_budget {D : Type} [Fintype D] {n m : ℕ} [Nonempty (Fin n)]
    (q : Probe.Law D) (v : D → PairWord (Fin n) m) (p : ℕ → ℝ) (T : Finset ℕ) :
    avg q (fun d => pairEditRate (v d)) +
      ∑ a ∈ T,(a:ℝ)*(p a-avg q (fun d => degreeShort p (v d) a)-
        avg (uniform (PairWord (Fin n) m)) (fun b => degreeShort p b a)) ≤ (2*(m:ℝ))/n := by
  have hn' : 0<n := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin n))
  have hn : (0:ℝ)<n := by exact_mod_cast hn'
  let f := fun d b => pairLoss (v d) b
  have hpoint (d : D) (b : PairWord (Fin n) m) :
      (f d b:ℝ)/n +
        ∑ a ∈ T,(a:ℝ)*(p a-degreeShort p (v d) a-degreeShort p b a)≤ (2*(m:ℝ))/n := by
    have he : (f d b:ℝ)+∑ a ∈ T,(a:ℝ)*
      (min (histogram (pairDegree (v d)) a) (histogram (pairDegree b) a):ℝ)≤2*(m:ℝ) :=
      by exact_mod_cast pair_overlap (v d) b T
    have hp (a : ℕ) : p a-degreeShort p (v d) a-degreeShort p b a ≤
        min (pairFrequency (v d) a) (pairFrequency b a) := by
      unfold degreeShort
      refine le_min ?_ ?_
      · linarith [le_max_right (0:ℝ) (p a-pairFrequency (v d) a),
          le_max_left (0:ℝ) (p a-pairFrequency b a)]
      · linarith [le_max_left (0:ℝ) (p a-pairFrequency (v d) a),
          le_max_right (0:ℝ) (p a-pairFrequency b a)]
    have hS := sum_le_sum (s:=T) (fun a _ => mul_le_mul_of_nonneg_left (hp a) (Nat.cast_nonneg a : (0:ℝ)≤a))
    refine (add_le_add (le_refl ((f d b:ℝ)/n)) hS).trans ?_
    unfold pairFrequency
    simp only [min_div_div_right hn.le, ← mul_div_assoc, ← sum_div, ← add_div]
    exact div_le_div_of_nonneg_right he hn.le
  have hh := Probe.mono q (fun d => Probe.mono (uniform (PairWord (Fin n) m)) (hpoint d))
  simp only [Probe.add,avg_finset_sum',Probe.scale,avg_sub,avg_const] at hh
  exact hh

variable {N M : ℕ → ℕ} {Z : ℕ → Type} [∀ i,Fintype (Z i)] [∀ i,Nonempty (Fin (N i))]

theorem portfolio_edits_vanish (v : ∀ i,Z i → PairWord (Fin (N i)) (M i))
    (q : ∀ i,Probe.Law (Z i)) (p : ℕ → ℝ) {d : ℝ}
    (hMass : HasSum (fun a : ℕ => (a:ℝ)*p a) d)
    (hDensity : Tendsto (fun i => 2*(M i:ℝ)/N i) atTop (𝓝 d))
    (hSource : ∀ a : ℕ,0<a → Tendsto (fun i => avg (q i) (fun t => degreeShort p (v i t) a)) atTop (𝓝 0))
    (hTarget : ∀ a : ℕ,0<a → Tendsto (fun i => avg (uniform (PairWord (Fin (N i)) (M i)))
      (fun b => degreeShort p b a)) atTop (𝓝 0)) :
    Tendsto (fun i => avg (q i) (fun t => pairEditRate (v i t))) atTop (𝓝 0) := by
  let L := fun (i a : ℕ) => (a:ℝ)*(p a-avg (q i) (fun t => degreeShort p (v i t) a)-
    avg (uniform (PairWord (Fin (N i)) (M i))) (fun b => degreeShort p b a))
  have hl (a : ℕ) : Tendsto (fun i => L i a) atTop (𝓝 ((a:ℝ)*p a)) := by
    by_cases h : a=0
    · simp [h,L]
    · have H := ((tendsto_const_nhds (x:=p a)).sub (hSource a (Nat.pos_of_ne_zero h))).sub (hTarget a (Nat.pos_of_ne_zero h))
      simpa only [sub_zero,L] using (tendsto_const_nhds (x:=(a:ℝ))).mul H
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (Probe.nonneg _ (fun t =>
      Probe.nonneg _ (fun b => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))))
  · intro ε hε
    obtain ⟨T,hT⟩ := (hMass.eventually (lt_mem_nhds (sub_lt_self d hε))).exists
    have hu : d - ∑ a ∈ T,(a:ℝ)*p a<ε := sub_lt_comm.mp hT
    have hlim := hDensity.sub (tendsto_finsetSum T (fun a _ => hl a))
    filter_upwards [hlim.eventually (gt_mem_nhds hu)] with i hi
    exact ((le_sub_iff_add_le).mpr (pair_budget (q i) (v i) p T)).trans_lt hi

end Response.ERLower

#print axioms Response.ERLower.portfolio_edits_vanish
