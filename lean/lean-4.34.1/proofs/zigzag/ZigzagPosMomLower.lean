module

public import ZigzagPosMomBadWindow
@[expose] public section

/-! The lower bound after integration over good single marks. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f : ℕ} {P : Finset (Block x)} {T E ε : ℝ}

def edgeExponent (x f : ℕ) (T : ℝ) :=
  (-(f:ℝ))*log 2-T*f/2+((ER.pairs x).card:ℝ)*T^2/8

theorem forceProd_exact (hb : 0 < b) (p : Shape P b k) :
    markMean (singleVertexMarkMass (4*b)) (forceProd P b k) = (1-topTilt x k b)^k := by
  let β := topTilt x k b
  have e := singleMark_block_product (by positivity : 0 < (4:ℝ)*b)
    (topBlocks P b) p.topDis (1-β) (-β)
  rw [p.top] at e
  refine Eq.trans ?_ e
  unfold forceProd markMean
  refine sum_congr rfl fun a _ => congrArg (singleVertexMarkMass (4*b) a*·) ?_
  refine prod_congr rfl fun U _ => ?_
  unfold highTagProb markSide dup β
  simp only [ite_true]
  ring

theorem select_lower (hb : 0 < b) (p : Shape P b k)
    (bad : markMean (singleVertexMarkMass (4*b)) (badProd P b k) ≤ ε*(1-topTilt x k b)^k)
    (one : ∀ a : Fin x → Bool, Good b k (dup a) true →
      exp E*forceProd P b k a ≤ finiteMean ((highMarkedTerm (b:=b) k P T (dup a) true).weight sets)) :
    (1-ε)*(exp E*(1-topTilt x k b)^k) ≤ finiteMean (mix b k P T) := by
  let μ := singleVertexMarkMass (x:=x) (4*b)
  have v : finiteMean (mix b k P T) =
      markMean μ (fun a => finiteMean (selectTerm b k P T a)) := by
    have d := exchange μ (selectTerm b k P T) (fun _ => 1)
    simp only [mul_one] at d
    exact d
  have m : exp E*(markMean μ (forceProd P b k)-markMean μ (badProd P b k)) ≤
      finiteMean (mix b k P T) := by
    rw [v]
    unfold markMean
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sub,mul_left_comm (exp E)]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ μ a from
      prod_nonneg fun _ _ => (vertexMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le)
    by_cases g : Good b k (dup a) true
    · simpa only [badProd,selectTerm,g,ite_true,sub_zero,finiteMean] using one a g
    simp [badProd,selectTerm,g,finiteMean]
  refine le_trans ?_ m
  rw [forceProd_exact hb p]
  unfold μ
  linarith only [mul_le_mul_of_nonneg_left bad (exp_pos E).le]

def rawTilt (x f : ℕ) := 2*(f:ℝ)/(ER.pairs x).card

theorem benchmark_eq (np : 0 < (ER.pairs x).card) (s : ℝ) :
    exp (edgeExponent x f (rawTilt x f)+s)*(1-topTilt x k b)^k =
      exp s*highGraphSingleBenchmark x k b f := by
  unfold highGraphSingleBenchmark
  let N := ((ER.pairs x).card:ℝ)
  have nn : N ≠ 0 := by unfold N; exact_mod_cast np.ne'
  have e : edgeExponent x f (rawTilt x f)+s = s+(-(f:ℝ)*log 2)+(-(f:ℝ)^2/(2*N)) := by
    unfold edgeExponent rawTilt N at *
    field_simp
    ring
  rw [e,exp_add,exp_add]
  have e' : exp (-(f:ℝ)*log 2) = (1/2:ℝ)^f := by
    rw [show -(f:ℝ)*log 2 = (f:ℝ)*(-log 2) by ring,exp_natCast_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [e']
  ring

theorem rawTilt_bound (hx : 2 ≤ x) (p : Shape P b k) (pf : (internal P).card = f) :
    |rawTilt x f| ≤ fBound x b := by
  have q := internal_card_bound p.dis p.cap
  rw [pf] at q
  rw [abs_of_nonneg (by unfold rawTilt; positivity)]
  exact highEdgeTilt_le hx q

theorem pairs_pos (hx : 2 ≤ x) : 0 < (ER.pairs x).card := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have q := (by positivity : 0 < (x:ℝ)^2/4).trans_le (pair_count_lower hx)
  exact_mod_cast q

set_option maxHeartbeats 1000000 in
theorem select_window {x b k : ℕ → ℕ} {δ ε : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))} {f : ℕ}, Shape P (b i) (k i) → (internal P).card = f →
      (1-ε)*(exp (-ε)*highGraphSingleBenchmark (x i) (k i) (b i) f) ≤
        finiteMean (mix (b i) (k i) P (rawTilt (x i) f)) := by
  have hz := zcap_order h hk
  have hU := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hz
  rw [zero_add] at hU
  have env := single_taggedGraphMass_window h hU (fcap_order h hk (fBound_order h)) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num : (0:ℝ)<2) ep
  have sm := hz.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  filter_upwards [peak_geometry h,bad_window h hk lo hi ep,env,sm] with i geom bad w small P f p pf
  have hx : 2 ≤ x i := by omega
  have hb : 2 ≤ b i := by omega
  have cap := rawTilt_bound hx p pf
  rw [← benchmark_eq (pairs_pos hx)]
  refine select_lower (by omega) p (bad p) ?_
  intro a g
  have lay := layout_single hb geom.2.2.1.le small.le p cap g
  let T := rawTilt (x i) f
  let m := highMarkedTerm (b:=b i) (k i) P T (dup a) true
  have e := w P p.dis p.cap lay.size (2*b i) (by push_cast; rfl) lay.degree m.field m.tag lay.field lay.tag
  have L := (highSingleGraphMass_mark_bound P T (dup a) p.dis p.cap hb small.le ε e).1
  rw [pf] at L
  exact L

#print axioms select_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
