module

public import Response.SumFree.Final.Rates
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem check (hj : Term (L+μ) (j:ℝ)) (hδ : T.δ = exp (-L+5*μ))
    (hr : r ≤ t) : T.Check j (exp (-r+30*μ)) (exp (-L-r+50*μ)) (exp (-L-r+50*μ)) := by
  have hx := (exponential (-r+30*μ))
  have hd := F.logBound hj
  have hh : Term (-L+4*μ) (Row.r T.N j) := by
    have he := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hj).div F.root.ge).sum (E := 3*μ) (small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
    exact (he.div F.root.ge).weak (by linarith only [F.large,F.late,F.early])
  have ht : 0 < T.q-T.Y := (exp_pos _).trans_le F.ordinary_low
  have hu := F.frac.cap.trans (exp_le_exp.mpr (show -L+5*μ ≤ -1 by
    linarith only [F.large,F.early,F.late]))
  rw [exp_neg] at hu
  have hf : T.δ ≤ 1/2 := hu.trans (by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1]))
  refine ⟨sub_pos.mp ht,?_,hf,hx.nonneg,(exp_pos _).le,(exp_pos _).le,
    (F.firstCap.weak ?_).cap,(F.secondCap.weak ?_).cap,(hd.weak ?_).cap,
    ((hx.mul F.firstMean).weak ?_).cap,((hx.mul F.secondMean).weak ?_).cap,
    ((hx.mul hd).weak ?_).cap,(F.uCost.weak ?_).cap,(F.zCost.weak ?_).cap,(F.logCost.weak ?_).cap⟩
  · rw [hδ]
    exact (hh.sum ((small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])).cap
  all_goals linarith only [F.large,F.early,hr]

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Stage (N n B h : ℕ) (L r μ a R : ℝ) : Prop where
  large : 1000 ≤ μ
  room : 5000*μ ≤ r
  growth : R ≤ 5000*μ
  volume : log N = 2*L
  small : 0 ≤ a
  loose : a ≤ 1
  length : Term (L+μ) (n:ℝ)
  terminal : r ≤ L - 3*time N n
  rep : Term μ (B:ℝ)
  order : Term μ (h:ℝ)

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem num : (N:ℝ) = exp (2*L) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [← F.volume,exp_log hn]

theorem sqr : √(N:ℝ) = exp L := by
  rw [F.num,two_mul,exp_add,sqrt_mul_self (exp_pos _).le]

omit [NeZero N] in
theorem early : r ≤ L :=
  F.terminal.trans (sub_le_self _ (by unfold time;positivity))

omit [NeZero N] in
theorem late (hj : j ≤ n) : r ≤ L - 3*time N j :=
  F.terminal.trans (by linarith [time_mono N hj])

omit [NeZero N] in
theorem indices (hj : j ≤ n) : Term (L+μ) (j:ℝ) :=
  natural ((Nat.cast_le.mpr hj).trans F.length.cap)

theorem mask (hj : j ≤ n) {c w : ℝ} (hw : 0 ≤ w)
    (hc : L + (3-c)*time N j ≤ w) :
    Term (w+7*μ) (target N j h 1 c R : ℝ) := by
  have hf : Term (w+μ) (scale N j 1 c (time N j)) := by
    unfold scale
    simp only [Nat.cast_one,pow_one]
    exact (((natural F.num.le).mul (F.indices hj)).mul (exponential _)).weak
      (by rw [F.volume];linarith)
  have hg : Term (4*μ) (exp (R/1500)) :=
    (exponential _).weak (by linarith [F.large,F.growth])
  have hh := (hg.mul hf).sum (E := w+6*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])
  have hz := F.order.sum (E := w+7*μ) hh (by linarith [F.large]) (by linarith [F.large])
  refine ⟨by positivity,?_⟩
  unfold target
  rw [Nat.cast_add]
  exact (add_le_add le_rfl (Nat.ceil_lt_add_one (mul_nonneg hg.nonneg hf.nonneg)).le).trans hz.cap

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

theorem marks {m : ℕ} {w : ℝ} (hm : Term (w+7*μ) (m:ℝ))
    (hμ : 1000 ≤ μ) (hw : 0 ≤ w) {x : ℝ} (hx : 0 ≤ x)
    (hb : x ≤ 500*m+100) : Term (w+10*μ) x := by
  have hh : Term μ 500 := small hμ (by norm_num) (by norm_num)
  have hg : Term μ 100 := small hμ (by norm_num) (by norm_num)
  exact ⟨hx,hb.trans ((hh.mul hm).sum hg (by linarith) (by linarith)).cap⟩

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem nonneg (hj : j ≤ n) : 0 ≤ L - 3*time N j := by
  linarith [F.large,F.room,F.late hj]

theorem lowCount (hj : j ≤ n) : Term (L+10*μ) (excluded N j h R) := by
  have hw := F.early
  have ht : 0 ≤ time N j := by unfold time;positivity
  have hi := F.mask hj (c := 4) (w := L) (by linarith [F.large,F.room]) (by linarith)
  apply marks hi F.large (by linarith [F.large,F.room]) (by unfold excluded;positivity)
  unfold excluded
  push_cast
  linarith

theorem opposite (hj : j ≤ n) : Term ((L-3*time N j)+10*μ) (defects N j h R) := by
  have ht : 0 ≤ time N j := by unfold time;positivity
  have hi := F.mask hj (c := 7) (F.nonneg hj) (by linarith)
  apply marks hi F.large (F.nonneg hj) (by unfold defects;positivity)
  unfold defects
  push_cast
  linarith

theorem misses (hj : j ≤ n) : Term ((L-3*time N j)+10*μ) (rejected N j h R) := by
  have hi := F.mask hj (c := 6) (F.nonneg hj) (by linarith)
  apply marks hi F.large (F.nonneg hj) (by unfold rejected;positivity)
  unfold rejected
  push_cast
  linarith

omit [NeZero N] in
theorem overlaps : Term (10*μ) (overlap h R) := by
  have hg : Term (4*μ) (exp (R/1500)) :=
    (exponential _).weak (by linarith [F.large,F.growth])
  have hh := F.order.sum (E := 6*μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hg) (by linarith [F.large]) (by linarith [F.large])
  have hi := hh.sum (E := 7*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 54) (by norm_num)).mul hi).sum (Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem min (j : ℕ) : exp (L+(L-3*time N j)-μ) ≤ minimum N j a := by
  unfold minimum
  apply exp_le_exp.mpr
  linarith [F.volume,F.loose,F.large]

omit [NeZero N] in
theorem max (j : ℕ) : Term (L+(L-3*time N j)+μ) (maximum N j a) := by
  unfold maximum
  exact (exponential _).weak (by linarith [F.volume,F.loose,F.large])

theorem degree (hj : j ≤ n) : Term ((L-3*time N j)+5*μ) (upperD N j a) := by
  have h := (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.indices hj)).div F.sqr.ge).sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num))
    (by linarith [F.large]) (by linarith [F.large])
  exact ((h.div F.sqr.ge).mul (F.max j)).weak (by linarith [F.large])

theorem pairs (j : ℕ) : Term (2*(L-3*time N j)+5*μ) (upperH N j a) :=
  (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).mul (F.max j).sq).div F.num.ge).weak (by linarith [F.large])

theorem profile (hj : j ≤ n) :
    Regime (data N j B h a R (exp (-L+5*μ))) L (L-3*time N j) μ :=
  ⟨F.large,F.room.trans (F.late hj),sub_le_self _ (by unfold time;positivity),
    F.num,F.sqr,F.min j,F.max j,F.rep.weak (by linarith [F.large]),
    F.overlaps,F.lowCount hj,F.opposite hj,F.misses hj,F.degree hj,F.pairs _,exponential _⟩

theorem daily (hj : j ≤ n) :
    (data N j B h a R (exp (-L+5*μ))).Check j
      (exp (-r+30*μ)) (exp (-L-r+50*μ)) (exp (-L-r+50*μ)) :=
  (F.profile hj).check (F.indices hj) rfl (F.late hj)

omit [NeZero N] in
theorem overall :
    (∑ _i ∈ range n, exp (-L-r+50*μ)) ≤ exp (-r+51*μ) := by
  rw [sum_const,card_range,nsmul_eq_mul]
  exact ((F.length.mul (exponential _)).weak (by linarith)).cap

omit [NeZero N] in
theorem alive : a < log N - 3*time N n := by
  linarith [F.volume,F.terminal,F.early,F.loose,F.large,F.room]

def terms : Terms N n B h a R (exp (-r+51*μ)) (exp (-r+30*μ)) where
  δ := fun _ => exp (-L+5*μ)
  jump := fun _ => exp (-r+30*μ)
  variance := fun _ => exp (-L-r+50*μ)
  bias := fun _ => exp (-L-r+50*μ)
  small := F.loose
  alive := F.alive
  positive := exp_pos _
  cap := fun _ _ => le_rfl
  nonneg := fun _ => (exp_pos _).le
  error := fun _ => (exp_pos _).le
  total := F.overall
  check := fun _ hi => F.daily hi.le

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem scaleBound {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    Term (35*μ) (overlapCost k B (overlap h R)) := by
  have hl := F.rep.sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hh := F.overlaps.sum (E := 11*μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul hl) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hv := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul hl).sum (E := 6*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact (hk.mul hh).sum ((hk.sq.mul hv).reduce (by norm_num : (1:ℝ) ≤ 2)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem lagBound (ha : Term (-100*μ) a) : Term (-L-99*μ) (lag N a) := by
  have h : exp (2*L) ≤ 2*N := F.num.ge.trans (by nlinarith)
  exact (ha.div F.sqr.ge).sum ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div h) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem error {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ)) :
    Term (-L-85*μ) (orbitError N n k B a (overlap h R)) :=
  (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hk).mul (F.lagBound ha)).sum ((F.scaleBound hk).div (F.min n))
    (by linarith only [F.large,F.room,F.early]) (by linarith only [F.terminal,F.large,F.room])

theorem cumulative {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ))
    (hj : j ≤ n) :
    Term (-84*μ) (j*orbitError N n k B a (overlap h R)) :=
  ((F.indices hj).mul (F.error ha hk)).weak (by linarith only [F.large,F.room,F.early])

theorem ν {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ)) :
    Term (-95*μ) (a+3*k*((n:ℝ)/N)) :=
  ha.sum (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hk).mul (F.length.div F.num.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

omit [NeZero N] in
theorem rare :
    Term (-100*μ) (n*exp (-log N+2+2*time N n)) :=
  (F.length.mul (exponential _)).weak (by linarith [F.volume,F.terminal,F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem scales (ha : Term (-100*μ) a) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R) :
    Scales N n B h a R := by
  have hl : 100000 ≤ L := by linarith [F.large,F.room,F.early]
  have hn : 14 ≤ N := by
    have hp := add_one_le_exp (2*L)
    rw [← F.num] at hp
    exact_mod_cast (show (14:ℝ) ≤ N by linarith)
  have hd : n ≤ N := by
    have ht := F.length.weak (show L+μ ≤ 2*L by linarith [F.large,F.room,F.early])
    exact_mod_cast ht.cap.trans F.num.ge
  have ho : Term (10*μ) (((6*h:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)).mul F.order).weak (by linarith [F.large])
  refine ⟨hn,hd,F.small,F.loose,hg,hb,hh,?_,?_,?_⟩
  · exact (F.ν ha ho).cap.trans
      ((exp_le_one_iff.mpr (by linarith [F.large])).trans (by norm_num))
  · exact F.rare.cap.trans (exp_le_one_iff.mpr (by linarith [F.large]))
  exact (F.cumulative ha ho le_rfl).cap.trans
    ((exp_le_one_iff.mpr (by linarith [F.large])).trans (by linarith [F.volume]))

theorem margin :
    Term (-2*r/5+2*μ) (F.terms.margin (exp (-2*r/5))) := by
  have hs : Term (-r+51*μ) (∑ _i ∈ range n, exp (-L-r+50*μ)) :=
    ⟨by positivity,F.overall⟩
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).sum hs (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem denominator :
    Term (-r+55*μ) (4 * exp (-r+51*μ) + 2 * exp (-2*r/5) * (2 * exp (-r+30*μ))) :=
  ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (exponential _)).sum (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).mul ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)))
    (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

omit [NeZero N] in
theorem noise (hl : Term μ L) :
    -(exp (-2*r/5)^2) /
      (4 * exp (-r+51*μ) + 2 * exp (-2*r/5) * (2 * exp (-r+30*μ))) ≤ -100*L := by
  rw [neg_div,neg_mul (100:ℝ) L,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  rw [sq,← exp_add]
  exact ((((Rates.small F.large (by norm_num : (0:ℝ) ≤ 100) (by norm_num)).mul hl).mul F.denominator).weak (by linarith only [F.large,F.room,F.early])).cap

theorem penaltyBound (hl : Term μ L) :
    Term (-90*L) (penalty N (exp (-r+51*μ)) (exp (-r+30*μ)) (exp (-2*r/5))) := by
  have he := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul (natural F.num.le)).sum (E := 2*L+2*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact (he.mul ((exponential _).weak (F.noise hl))).weak (by linarith only [F.large,F.room,F.early])

theorem price (hl : Term μ L) :
    Term (-70*L) (firstPrice N (exp (-r+51*μ)) (exp (-r+30*μ)) (exp (-2*r/5))) :=
  (exponential _).sum (F.penaltyBound hl) (by linarith [F.volume,F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

theorem Term.max (h : Term E₀ x₀) (g : Term E₁ x₁)
    (ha : E₀ ≤ E) (hb : E₁ ≤ E) : Term E (max x₀ x₁) :=
  ⟨h.nonneg.trans (le_max_left _ _),max_le (h.weak ha).cap (g.weak hb).cap⟩

theorem Term.total {f : ℕ → ℝ} (h : Term E₀ (n:ℝ)) (hf : ∀ i < n, Term E₁ (f i)) :
    Term (E₀+E₁) (∑ i ∈ range n, f i) := by
  refine ⟨sum_nonneg (fun i hi => (hf i (mem_range.mp hi)).nonneg),?_⟩
  apply (sum_le_sum (fun i hi => (hf i (mem_range.mp hi)).cap)).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  exact (h.mul (exponential _)).cap

theorem amp (N i : ℕ) [NeZero N] :
    amplification N i ≤ 6*(time N (i+1)-time N i)+14/√(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold amplification feedback Row.r time
  push_cast
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * (2*(i:ℝ)+1)) (sq_sqrt hn.le)]

theorem amplification_sum (N o j : ℕ) [NeZero N] :
    (∑ l ∈ range j, amplification N (o+l)) ≤
       6*(time N (o+j)-time N o) + 14*((j:ℝ)/√(N:ℝ)) := by
  apply (sum_le_sum (fun l _ => amp N (o+l))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h := sum_range_sub (fun l => time N (o+l)) j
  simp only [← Nat.add_assoc,Nat.add_zero] at h
  rw [h]
  exact le_of_eq (by ring)

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem feedbackBound (hj : j ≤ n) : Term (-L+6*μ) (feedback N j) := by
  have h := (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.indices hj)).div F.sqr.ge).sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num))
    (by linarith [F.large]) (by linarith [F.large])
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (h.div F.sqr.ge)).sum ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).div F.sqr.ge) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem updateBound (hj : o+j ≤ n) (hi : Term (-r/10) I) (hy : Term (-r/10) y) :
    Term (-r/10+14*μ) (update N o j I (F.terms.margin (exp (-2*r/5))) y) := by
  have hj' := F.indices (show j ≤ n by omega)
  let M := F.terms.margin (exp (-2*r/5))
  have hm : Term (-2*r/5+2*μ) M := F.margin
  have he := hi.sum (E := -r/10+μ) hm (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hh := he.sum (E := -r/10+3*μ) (hj'.mul (hy.div F.sqr.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hz : Term (-r/10+5*μ) (improvedZ N j I M y) :=
    he.sum (hj'.mul (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).div F.sqr.ge).mul ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hy))) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hu : ∀ l < j, Term (-L-r/10+8*μ)
      (2/√(N:ℝ)*improvedZ N j I M y + feedback N (o+l)*y) :=
    fun _ hl => (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).div F.sqr.ge).mul hz).sum ((F.feedbackBound (by omega)).mul hy)
      (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hw := hi.sum (E := -r/10+μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hm) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hf := hw.sum (E := -r/10+11*μ) (hj'.total hu) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact hf.max hh (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem extendBound (hj : j ≤ n) (hi : Term E I) (he : -r/3 ≤ E)
    (hd : 6*(time N (o+j)-time N o) + 14*((j:ℝ)/√(N:ℝ)) ≤ r/50) :
    Term (E + r/50 + 6*μ) (extend N o j I (F.terms.margin (exp (-2*r/5)))) := by
  have hle : -2*r/5+3*μ+1 ≤ E+μ := by linarith [F.large,F.room]
  have hu := hi.sum (E := E+μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.margin) (by linarith only [F.large,F.room,F.early]) (by linarith only [hle])
  have hv := hi.sum (E := E+μ) F.margin (by linarith only [F.large,F.room,F.early]) (by linarith [F.large])
  have hg := ((exponential _).weak ((amplification_sum N o j).trans hd))
  have hr := hu.mul hg
  have hs := hv.sum (E := E+r/50+4*μ) ((F.indices hj).mul (hr.div F.sqr.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact hr.max hs (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem initial (hl : Term μ L) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R)
    (hr : 999*L/1000 ≤ r) (ha : a = exp (-L/5)) (hp : exp (-70*L) ≤ p)
    (hn : (n:ℝ)/√(N:ℝ) ≤ μ) (o : ℕ) :
    Schedule N B h o R a n a p := by
  have hs : Term (-100*μ) a := by rw [ha];exact (exponential _).weak (by linarith only [F.large,F.room,F.early])
  have h0 : Term (-r/3) (60/N) := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 60) (by norm_num)).div F.num.ge).weak (by linarith only [F.large,F.room,F.early])
  have hd : 6*(time N (0+n)-time N 0) + 14*((n:ℝ)/√(N:ℝ)) ≤ r/50 := by
    rw [zero_add,show time N 0 = 0 by simp [time]]
    linarith only [F.large,F.room,F.early,F.terminal,hr,hn]
  have he := F.extendBound le_rfl h0 le_rfl hd
  apply Schedule.initial (F.scales hs hg hb hh) F.terms (exp_pos (-2*r/5)) _ ((F.price hl).cap.trans hp)
  exact (he.weak (show _ ≤ -L/5 by linarith only [F.room,F.large,F.early,hr])).cap.trans ha.ge

theorem restart (hj : o+j ≤ n) (hi : Term (-r/10) I) (hy : Term (-r/10) y)
    (hd : 6*(time N n - time N (o+j)) + 14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r/50) :
    extend N (o+j) (n-(o+j))
      (update N o j I (F.terms.margin (exp (-2*r/5))) y)
      (F.terms.margin (exp (-2*r/5))) ≤ exp (-r/30) := by
  have hh := F.extendBound (o := o+j) (j := n-(o+j)) (by omega) (F.updateBound hj hi hy)
    (by linarith only [F.large,F.room,F.early]) (by rw [Nat.add_sub_of_le hj];exact hd)
  exact (hh.weak (by linarith only [F.large,F.room,F.early])).cap

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem renew {u r₀ μ₀ p' : ℝ} (hl : Term μ L) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R)
    (ha : a = exp (-r/30)) (hu : u ≤ a)
    (H : Stage N (o+j) B h L r₀ μ₀ u R) (P : Schedule N B h o R I (o+j) u p)
    (S : RestartScale N o j B h R I u p y H.terms.bias)
    (hp : p + renewal S (exp (-r₀+51*μ₀)) (exp (-r₀+30*μ₀)) + exp (-70*L) ≤ p')
    (hj : o+j ≤ n) (hj' : 0 < j) (hi : Term (-r/10) I) (hy : Term (-r/10) y)
    (hd : 6*(time N n - time N (o+j)) + 14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r/50) :
    Schedule N B h o R I n a p' := by
  have hs : Term (-100*μ) a := by rw [ha];exact (exponential _).weak (by linarith only [F.large,F.room,F.early])
  exact Schedule.renew P H.terms S (F.scales hs hg hb hh) F.terms (exp_pos (-2*r/5)) hj hj' hu hy.nonneg
    ((F.restart hj hi hy hd).trans ha.ge) ((add_le_add le_rfl (F.price hl).cap).trans hp)

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def d (j : ℕ) (t : ℝ) := 3*j*exp (-3*t)
def excess (N m : ℕ) (g : ℝ) :=
  ((m:ℝ)+1)^2*complexity m*exp (-g*log N)/(3:ℝ)^m
def bulk (j m : ℕ) (t ν ε α : ℝ) :=
  exp (ε + m*α)*(1+(j:ℝ)*exp (ν+2*t))^(2*m)

theorem normalized (N m j : ℕ) (t ν ε g α : ℝ) (hv : ν+log N=α) (hn : 0 < N) :
    momentCost N m j t ν ε g =
      d j t ^m * bulk j m t ν ε α * (1+excess N m g) := by
  have he : exp (ε+m*ν-3*m*t)*(N:ℝ)^m =
      exp (-3*t)^m * exp (ε+m*α) := by
    nth_rw 1 [← exp_log (by exact_mod_cast hn : 0 < (N:ℝ))]
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,← hv]
    congr 1
    ring
  unfold momentCost principalCost d bulk excess
  rw [show (j:ℝ)^m * exp (ε+m*ν-3*m*t) * (1+j*exp (ν+2*t))^(2*m)*(N:ℝ)^m =
    j^m * (exp (ε+m*ν-3*m*t)*(N:ℝ)^m) * (1+j*exp (ν+2*t))^(2*m) by ring,
    he,mul_pow (3*j:ℝ),mul_pow (3:ℝ)]
  field_simp

theorem gross (j m : ℕ) (t ν ε α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    bulk j m t ν ε α * (1+x) ≤
      exp (ε + m*α + 2*m*(j*exp (ν+2*t)) + x) := by
  unfold bulk
  conv_rhs => rw [exp_add,exp_add]
  rw [show (2:ℝ)*m*((j:ℝ)*exp (ν+2*t)) =
    ((2*m:ℕ):ℝ)*((j:ℝ)*exp (ν+2*t)) by push_cast;rfl,exp_natCast_mul]
  have h₁ : 1+j*exp (ν+2*t) ≤ exp (j*exp (ν+2*t)) := by linarith [add_one_le_exp (j*exp (ν+2*t))]
  have h₂ : 1+x ≤ exp x := by linarith [add_one_le_exp x]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _)
    (exp_pos _).le) h₂ (by positivity) (by positivity)

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) : exp x ≤ 1+2*x := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).2
  nlinarith

theorem exp_saving {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp x)
    (show 0 ≤ 1-x/2 by linarith)
  nlinarith

def base (μ : ℝ) := exp (-exp (-75*μ))

theorem base_slack (hm : 1000 ≤ μ) : base μ ≤ 1-exp (-75*μ)/2 :=
  exp_saving (exp_pos _).le (exp_le_one_iff.mpr (by linarith))

theorem base_below (hk : Term μ (m:ℝ)) :
    1-exp (-74*μ) ≤ (base μ)^m := by
  unfold base
  rw [← exp_natCast_mul]
  have hh := (hk.mul (exponential (-75*μ))).weak (show μ+ -75*μ ≤ -74*μ by linarith)
  linarith [hh.cap,add_one_le_exp ((m:ℝ)* -exp (-75*μ))]

theorem cost_price (hm : 1000 ≤ μ) (hk : Term μ (m:ℝ)) (hp : 0 ≤ p)
    (h : x₀ ≤ exp (exp (-70*μ))) :
    x₀ - (base μ)^m * (1-p) ≤ exp (-68*μ) + p := by
  have hg : (base μ)^m ≤ 1 := pow_le_one₀ (by unfold base;positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  have he := exp_small (exp_pos (-70*μ)).le (exp_le_one_iff.mpr (by linarith))
  have ha : 2*exp (-70*μ)+exp (-74*μ) ≤ exp (-68*μ) :=
    (((Rates.small hm (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).sum (exponential _) (by linarith) (by linarith)).cap
  linarith [mul_le_mul_of_nonneg_right hg hp,base_below hk]

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
omit [NeZero N] in

theorem gross_limit (hm : 1000 ≤ μ) (hk : Term μ (m:ℝ)) (hε : Term (-84*μ) ε)
    (hα : Term (-95*μ) α) (hρ : Term (-100*μ) (j*exp (x₁+2*t)))
    (he : Term (-80*μ) (excess N m g)) :
    bulk j m t x₁ ε α * (1+excess N m g) ≤ exp (exp (-70*μ)) := by
  apply (gross j m t x₁ ε α he.nonneg).trans
  apply exp_le_exp.mpr
  have h0 := hε.sum (E := -82*μ) (hk.mul hα) (by linarith) (by linarith)
  have h1 := h0.sum (E := -81*μ) (((Rates.small hm (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hk).mul hρ) (by linarith) (by linarith)
  exact (h1.sum he (by linarith) (by linarith)).cap

theorem moment_limit (hm : 1000 ≤ μ) (hj : 0 < j) (hk : Term μ (m:ℝ))
    (hp : 0 ≤ p) (hε : Term (-84*μ) ε)
    (hα : Term (-95*μ) (x₁+log N)) (hρ : Term (-100*μ) (j*exp (x₁+2*t)))
    (he : Term (-80*μ) (excess N m g)) :
    momentCost N m j t x₁ ε g / d j t ^m - base μ ^m * (1-p) ≤ exp (-68*μ)+p := by
  apply cost_price hm hk hp
  rw [normalized N m j t x₁ ε g _ rfl (NeZero.pos N),mul_assoc]
  rw [mul_div_cancel_left₀ _ (show d j t ^m ≠ 0 by unfold d;positivity)]
  exact gross_limit hm hk hε hα hρ he

omit [NeZero N] in
theorem excess_limit (hm : 1000 ≤ μ) (hg : 5000*μ ≤ g*log N)
    (hc : ((m:ℝ)+1)^2*complexity m ≤ exp (100*μ)) :
    Term (-80*μ) (excess N m g) := by
  have hh : Term (100*μ) (((m:ℝ)+1)^2*complexity m) :=
    ⟨by unfold complexity;positivity,hc⟩
  exact ((hh.mul (exponential _)).reduce (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).weak
    (by linarith)

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def norm (N j : ℕ) := d j (time N j)
def intensity (N j : ℕ) := N/(6*(j:ℝ)^2)

structure Window (N n B h j : ℕ) (L r μ a R : ℝ) : Prop where
  stage : Stage N n B h L r μ a R
  before : j ≤ n
  start : √(N:ℝ) ≤ j
  accuracy : Term (-100*μ) a

namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem low : exp (L-3*time N j) ≤ norm N j := by
  have hp := F.start
  rw [F.stage.sqr] at hp
  unfold norm d
  rw [sub_eq_add_neg,exp_add,neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_pos L]) (exp_pos _).le

theorem minimum_eq : minimum N j a = √(N:ℝ)*exp (L-3*time N j)*exp (-a) := by
  rw [minimum,F.stage.volume,F.stage.sqr,← exp_add,← exp_add];congr 1;ring

theorem maximum_eq : maximum N j a = √(N:ℝ)*exp (L-3*time N j)*exp a := by
  rw [maximum,F.stage.volume,F.stage.sqr,← exp_add,← exp_add];congr 1;ring

theorem size_low : 3*j*minimum N j a/N = norm N j*exp (-a) := by
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  unfold minimum norm d
  rw [show log N - 3*time N j - a = log N + (-3*time N j) + -a by ring,
    exp_add,exp_add,exp_log hn]
  field_simp

theorem size_high : 3*j*maximum N j a/N = norm N j*exp a := by
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  unfold maximum norm d
  rw [show log N - 3*time N j + a = log N + (-3*time N j) + a by ring,
    exp_add,exp_add,exp_log hn]
  field_simp

omit [NeZero N] in
theorem half : a ≤ 1/2 := by
  apply F.accuracy.cap.trans
  rw [neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (100*μ),F.stage.large])

theorem gap : gapD N j a (norm N j) ≤ norm N j*(4*a) := by
  have hd := (exp_pos _).trans_le F.low
  have ha := F.stage.small
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  have hs : maximum N j a/√(N:ℝ) ≤ 2*norm N j := by
    rw [F.maximum_eq,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
    have h : exp a ≤ 2 := (exp_small ha F.stage.loose).trans (by linarith [F.half])
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul F.low h (exp_pos _).le hd.le
  have hp := mul_le_mul_of_nonneg_left hs ha
  unfold gapD lowD highD
  rw [F.size_low,F.size_high]
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) hd.le]
  nlinarith [mul_le_mul_of_nonneg_left (exp_small ha F.stage.loose) hd.le]

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

omit [NeZero N] in
theorem atTime : 5000*μ ≤ L-3*time N j :=
  F.stage.room.trans (F.stage.late F.before)

theorem correctionBound : correction B h R ≤ norm N j*exp (-100*μ) := by
  have hf := F.stage
  have hb := hf.rep.sum (E := 3*μ) (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith [hf.large]) (by linarith [hf.large])
  have hu := hf.overlaps.sum (E := 12*μ) ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul hb) (by linarith [hf.large])
    (by linarith [hf.large])
  have he := hu.sum (E := 14*μ) (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith [hf.large]) (by linarith [hf.large])
  apply le_trans _ (mul_le_mul_of_nonneg_right F.low (exp_pos (-100*μ)).le)
  rw [← exp_add]
  exact (he.weak (by linarith [F.atTime,hf.large])).cap

theorem lower : base μ * norm N j ≤ lowD N j a - correction B h R := by
  have hp := F.stage.large
  have hd := (exp_pos _).trans_le F.low
  have he : 4*a+exp (-100*μ) ≤ exp (-75*μ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    have hu := ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.accuracy).sum (E := -97*μ) (exponential (-100*μ))
      (by linarith) (by linarith)
    exact ((hu.mul (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).weak (by linarith)).cap
  have hl := (le_max_left _ _).trans F.gap
  nlinarith [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left (base_slack hp) hd.le,F.correctionBound]

theorem high : highD N j a ≤ 2 * norm N j := by
  have hp := F.stage.large
  have hd := (exp_pos _).trans_le F.low
  have he : 4*a ≤ 1 :=
    ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.accuracy).cap.trans (exp_le_one_iff.mpr (by linarith))
  have hl := (le_max_right _ _).trans F.gap
  nlinarith [mul_le_mul_of_nonneg_left he hd.le]

theorem room : excluded N j h R < minimum N j a := by
  apply (F.stage.lowCount F.before).cap.trans_lt
  apply lt_of_lt_of_le _ (F.stage.min j)
  exact exp_lt_exp.mpr (by linarith [F.atTime,F.stage.large])

theorem box : Box N j B h a R (norm N j) (base μ) 2 :=
  ⟨F.stage.alive.trans_le (by linarith [time_mono N F.before]),
    F.room,(exp_pos _).trans_le F.low,(exp_pos _).le,by norm_num,F.lower,F.high⟩

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def cutoffPrice (μ : ℝ) (k : ℕ) := exp (-(μ/1000000)/(2*k:ℕ))
def lossRate (L r : ℝ) := r/(2*L)
def shift (N n k : ℕ) (a : ℝ) := -log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N)

structure Order (L r μ : ℝ) (k : ℕ) : Prop where
  half : 0 < k
  order : Term μ ((2*k:ℕ):ℝ)
  long : 4+4*lossRate L r ≤ ((2*k:ℕ):ℝ)*lossRate L r
  cost : (((2*k:ℕ):ℝ)+1)^2*complexity (2*k) ≤ exp (100*μ)

namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem enough : 0 < j := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  exact Nat.cast_pos.mp ((Real.sqrt_pos.mpr hn).trans_le F.start)

theorem lowLog (k : ℕ) : -log N/2 ≤ log j + shift N n k a := by
  have h := F.start
  rw [F.stage.sqr] at h
  have hh := log_le_log (exp_pos _) h
  rw [log_exp] at hh
  unfold shift
  linarith [F.stage.small,F.stage.volume,
    show 0 ≤ 3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N) by positivity]

omit [NeZero N] in
theorem indexBound (K : Order L r μ k) : Term (10*μ) (((4*(2*k):ℕ):ℝ)) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul K.order).weak (by linarith [F.stage.large])

theorem shifted (K : Order L r μ k) : Term (-95*μ) (shift N n k a + log N) := by
  unfold shift
  rw [show -log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N)+log N =
    a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N) by ring]
  exact F.stage.ν F.accuracy (F.indexBound K)

theorem highLog (K : Order L r μ k) :
    Term (-100*μ) (j*exp (shift N n k a+2*time N j)) := by
  have hh : shift N n k a + log N ≤ 1 :=
    (F.shifted K).cap.trans (exp_le_one_iff.mpr (by linarith [F.stage.large]))
  refine ⟨by positivity,le_trans ?_ F.stage.rare.cap⟩
  apply mul_le_mul (Nat.cast_le.mpr F.before) _ (by positivity) (by positivity)
  exact exp_le_exp.mpr (by linarith [time_mono N F.before])

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

omit [NeZero N] in
theorem positive : 0 < L := by linarith [F.stage.room,F.stage.large,F.stage.early]

def trace (K : Order L r μ k) :
    TraceScale N n j B h k a R (norm N j) (base μ) (cutoffPrice μ k) 2 where
  box := F.box
  half := K.half
  positive := exp_pos _
  β := (3*time N j)/(2*L)
  g := lossRate L r
  scale := div_nonneg (by unfold time;positivity) (by have := F.positive;positivity)
  gap := div_pos (by linarith [F.stage.room,F.stage.large]) (by have := F.positive;positivity)
  slack := by
    unfold lossRate
    rw [← add_div,div_le_iff₀ (by have := F.positive;positivity)]
    linarith [F.stage.late F.before]
  length := K.long
  start := F.enough
  exponent := by
    rw [F.stage.volume,div_mul_cancel₀ _ (by have := F.positive;positivity)]
  low := F.lowLog k
  high := (F.highLog K).cap.trans (exp_le_one_iff.mpr (by linarith [F.stage.large]))

theorem moment (K : Order L r μ k) (hp : 0 ≤ p) :
    (F.trace K).total / (norm N j)^(2*k) - (base μ)^(2*k)*(1-p) ≤ exp (-68*μ)+p := by
  have hk := F.stage.cumulative F.accuracy (F.indexBound K) F.before
  have hg : 5000*μ ≤ lossRate L r*log N := by
    unfold lossRate
    rw [F.stage.volume,div_mul_cancel₀ _ (by have := F.positive;positivity)]
    exact F.stage.room
  exact moment_limit F.stage.large F.enough K.order hp hk (F.shifted K) (F.highLog K)
    (excess_limit F.stage.large hg K.cost)

theorem trace_price (hm : 1000000 ≤ μ) (K : Order L r μ k) (hp : Term (-20*μ) p) :
    (F.trace K).price p ≤ exp (-20*μ+μ/100000) := by
  have he : cutoffPrice μ k ^ (2*k) = exp (-(μ/1000000)) := by
    have hk := K.half
    rw [cutoffPrice,← exp_natCast_mul,mul_div_cancel₀ _ (by positivity)]
  unfold TraceScale.price
  rw [he]
  have ha := F.moment K hp.nonneg
  have hh := (exponential (-68*μ)).sum (E := -20*μ+1) hp
    (by linarith [F.stage.large]) (by linarith)
  apply (div_le_div_of_nonneg_right ha (exp_pos _).le).trans
  exact ((hh.div (le_refl (exp (-(μ/1000000))))).weak (by linarith [hm])).cap

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

def width (N j : ℕ) := √(N:ℝ)*exp (-3*time N j)

theorem width_eq : width N j = exp (L-3*time N j) := by
  rw [width,F.stage.sqr,sub_eq_add_neg,exp_add,neg_mul]

theorem qmin : √(N:ℝ) * width N j / 2 ≤ minimum N j a := by
  rw [F.width_eq,F.minimum_eq]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [F.half,add_one_le_exp (-a)]) (by positivity)

theorem qmax : maximum N j a ≤ 2 * √(N:ℝ) * width N j := by
  rw [F.width_eq,F.maximum_eq,mul_assoc (2:ℝ),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((exp_small F.stage.small F.stage.loose).trans
    (by linarith [F.half])) (by positivity)

theorem norm_eq : norm N j = 3*((j:ℝ)/√(N:ℝ))*width N j := by
  have hn := F.stage.num
  have hp : 0 < (N:ℝ) := hn.symm ▸ exp_pos _
  unfold norm d width
  field_simp

theorem norm_cap (hn : (n:ℝ)/√(N:ℝ) ≤ μ) :
    norm N j ≤ 3*μ*width N j := by
  rw [F.norm_eq]
  have h : ((j:ℝ)/√(N:ℝ)) ≤ μ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr F.before) (by positivity)).trans hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (by unfold width;positivity)

theorem Hbound : highH N j a ≤ 10*(width N j)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh := pow_le_pow_left₀ (by unfold maximum;positivity) F.qmax 2
  rw [mul_pow,mul_pow,sq_sqrt hn.le] at hh
  unfold highH
  have ha := mul_le_mul_of_nonneg_right F.stage.loose
    (by positivity : 0 ≤ (maximum N j a)^2 / N)
  field_simp at ha ⊢
  nlinarith

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem growth {c : ℝ} (hc : 0 ≤ c) (hd : D ≤ c * width N j) :
    maxGrowth N j a D (2*highH N j a) ≤ (162+4*c)/√(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hm : 0 < minimum N j a := exp_pos _
  have h1 : 1/minimum N j a*(2*D) ≤ 4*c/√(N:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left F.qmin hc
    have hu := mul_le_mul_of_nonneg_left hd (sqrt_nonneg (N:ℝ))
    field_simp
    linarith
  have h2 : √(N:ℝ)/(minimum N j a)^2*(2*(2*highH N j a)) ≤ 160/√(N:ℝ) := by
    have hl := pow_le_pow_left₀ (by unfold width;positivity) F.qmin 2
    rw [div_pow,mul_pow,sq_sqrt hn.le] at hl
    have hu := mul_le_mul_of_nonneg_left F.Hbound hn.le
    field_simp
    rw [sq_sqrt hn.le]
    linarith
  unfold maxGrowth
  apply (add_le_add (add_le_add le_rfl h1) h2).trans
  exact le_of_eq (by ring)

theorem slow (hn : (n:ℝ)/√(N:ℝ) ≤ μ) :
    maxGrowth N j a (highD N j a) (2*highH N j a) ≤ 200/√(N:ℝ) + 24*μ/√(N:ℝ) := by
  have hh := F.high.trans (mul_le_mul_of_nonneg_left (F.norm_cap hn) (by norm_num))
  rw [show 2*(3*μ*width N j) = 6*μ*width N j by ring] at hh
  apply (F.growth (by linarith [F.stage.large]) hh).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem fast (hn : (n:ℝ)/√(N:ℝ) ≤ μ) {ξ : ℝ} {l : ℕ}
    (hx : (2*(2:ℝ)+l)*ξ ≤ 1/μ) :
    maxGrowth N j a (boundary B h R (norm N j) 2 l ξ) (2*highH N j a) ≤ 200/√(N:ℝ) := by
  have hm := F.stage.large
  have hp : 0 < μ := by linarith
  have hq : 0 < norm N j := F.box.positive
  have h1 : exp (-100*μ) ≤ 1/μ := by
    rw [neg_mul,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le hp (by linarith [add_one_le_exp (100*μ)])
  have h2 := F.correctionBound.trans (mul_le_mul_of_nonneg_left h1 hq.le)
  have h3 := mul_le_mul_of_nonneg_left hx hq.le
  have he : boundary B h R (norm N j) 2 l ξ ≤ 6*width N j := by
    unfold boundary
    unfold correction at h2
    have hh := F.norm_cap hn
    have hu : norm N j*(1/μ) ≤ 3*width N j := by field_simp;linarith
    linarith
  exact (F.growth (by norm_num) he).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

structure Base (N o j B h : ℕ) (L r μ a R I : ℝ) (k q : ℕ) : Prop where
  stage : Stage N (o+j) B h L r μ a R
  early : √(N:ℝ) ≤ o
  endTime : ((o+j:ℕ):ℝ)/√(N:ℝ) ≤ μ
  large : 1000000 ≤ μ
  accuracy : Term (-100*μ) a
  initial : Term (-r/5) I
  order : Order L r μ k
  volume : Term μ ((N:ℝ)^(((q+2:ℕ):ℝ)⁻¹))

namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

omit [NeZero N] in
theorem window {i : ℕ} (hi : i ∈ interval o j) :
    Window N (o+j) B h i L r μ a R := by
  refine ⟨F.stage,below hi,?_,F.accuracy⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact F.early.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

omit [NeZero N] in
theorem range_bound {l : ℕ} (hl : l ≤ j) :
    (l:ℝ)/√(N:ℝ) ≤ μ :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show l ≤ o+j by omega)) (by positivity)).trans
    F.endTime

omit [NeZero N] in
theorem growth {l : ℕ} (hl : l ≤ j) :
    (∑ _i ∈ range l, 200/√(N:ℝ)) + 1 ≤ 201*μ := by
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_left_comm]
  linarith [F.range_bound hl,F.large]

theorem drift {l : ℕ} (hl : l ≤ j) :
    Term (-r+51*μ) (∑ i ∈ range l, F.stage.terms.bias (o+i)) := by
  have hn := F.stage.indices (show l ≤ o+j by omega)
  exact (hn.total (fun _ _ => exponential (-L-r+50*μ))).weak (by linarith)

theorem estimate {l : ℕ} (hl : l ≤ j) :
    limitError N q l I (exp (-2*r/5)) 1 (fun _ => 200/√(N:ℝ))
      (fun i => F.stage.terms.bias (o+i)) ≤ exp (-r/10) := by
  have hm := F.large
  have hr := F.stage.room
  have he := F.initial.sum (E := -r/5+μ) ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential (-2*r/5)))
    (by linarith) (by linarith)
  have hh := he.sum (E := -r/5+2*μ) (F.drift hl) (by linarith) (by linarith)
  have ht := (F.volume.mul ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hh)).mul ((exponential _).weak (F.growth hl))
  exact (ht.weak (by linarith)).cap

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

def noise (μ : ℝ) := 2*exp (-20*μ+μ/100000)

theorem trace (hp : Term (-20*μ) p) {i : ℕ} (hi : i ∈ interval o j) :
    p + ((F.window hi).trace F.order).price p ≤ noise μ := by
  unfold noise
  rw [two_mul]
  exact add_le_add (hp.weak (by linarith [F.large])).cap
    ((F.window hi).trace_price F.large F.order hp)

theorem rows {l : ℕ} (hl : l < j) :
    0 < highD N (o+l) a ∧ 0 < 2*highH N (o+l) a := by
  have ha := F.stage.small
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := (F.window (show o+l ∈ interval o j from
    mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).enough
  unfold highD highH maximum
  have h : 0 < ((o+l:ℕ):ℝ) := Nat.cast_pos.mpr hp
  constructor <;> positivity

def refineRows (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) :
    RestartScale N o j B h R I a p (exp (-r/10)) F.stage.terms.bias where
  q := q
  d := norm N
  c := fun _ => base μ
  δ := fun _ => cutoffPrice μ k
  k := fun _ => k
  r := fun _ => 200/√(N:ℝ)
  ω := fun _ => 24*μ/√(N:ℝ)
  e := fun _ => noise μ
  L := fun _ => 2
  K := 1
  b := exp (-2*r/5)
  hb := exp_pos _
  hi := F.initial.nonneg
  hc := zero_le_one
  nonneg := F.accuracy.nonneg
  openAt := F.stage.alive
  hw := by intros;have := F.large;positivity
  hr := by intros;positivity
  positive := fun _ hl => F.rows hl
  F := fun _ hi => (F.window hi).trace F.order
  D := fun _ _ => D
  fast := fun l hl => (F.window (show o+l ∈ interval o j from
    mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).fast F.endTime hx
  slow := fun l hl => by
    rw [one_mul]
    exact (F.window (show o+l ∈ interval o j from
      mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).slow F.endTime
  ht := fun _ hi => F.trace hp hi
  bound := fun _ hl => F.estimate hl

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

omit [NeZero N] in
theorem contribution (hh : 48*μ^2 ≤ exp (μ/100000)) :
    Term (-20*μ+μ/50000)
      (∑ _i ∈ interval o j, 24*μ/√(N:ℝ)*noise μ) := by
  have hp : 0 < μ := by linarith [F.large]
  have hj : (interval o j).card ≤ j := card_image_le.trans (card_range _).le
  have hn := F.range_bound (le_refl j)
  rw [sum_const,nsmul_eq_mul]
  unfold noise
  refine ⟨by positivity,?_⟩
  have hu : ((interval o j).card:ℝ)/√(N:ℝ) ≤ μ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans hn
  have hv : ((interval o j).card:ℝ)*(24*μ/√(N:ℝ)*2) ≤ exp (μ/100000) := by
    apply le_trans _ hh
    rw [show ((interval o j).card:ℝ)*(24*μ/√(N:ℝ)*2) = 48*(μ*(((interval o j).card:ℝ)/√(N:ℝ))) by ring]
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  rw [← mul_assoc (24*μ/√(N:ℝ)),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans
  rw [← exp_add];exact le_of_eq (by congr 1;ring)

theorem cost (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) (hl : Term μ L)
    (hh : 48*μ^2 ≤ exp (μ/100000)) :
    Term (-20*μ+μ/50000+1)
      (renewal (F.refineRows hp D hx) (exp (-r+51*μ)) (exp (-r+30*μ))) := by
  have hm := F.large
  have hs := F.stage.room.trans F.stage.early
  have he := (((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (natural F.stage.num.le)).mul
    ((exponential _).weak (F.stage.noise hl)))
  exact he.sum (F.contribution hh) (by linarith) (by linarith)

theorem paid (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) (hl : Term μ L)
    (hh : 48*μ^2 ≤ exp (μ/100000)) {μ' : ℝ} (hs : μ' ≤ 9999*μ/10000) :
    p + renewal (F.refineRows hp D hx) (exp (-r+51*μ)) (exp (-r+30*μ)) + exp (-70*L)
      ≤ exp (-20*μ') := by
  have hm := F.large
  have ht := F.stage.room.trans F.stage.early
  have hu := hp.sum (E := -20*μ+μ/50000+2) (F.cost hp D hx hl hh) (by linarith) (by linarith)
  exact (hu.sum (exponential _) (by linarith) (by linarith)).cap
end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

theorem advance {r' μ' : ℝ}
    (P : Schedule N B h o R I (o+j) a (exp (-20*μ)))
    (D : Levels N q 2 (cutoffPrice μ k)) (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ)
    (hl : Term μ L) (hh : 48*μ^2 ≤ exp (μ/100000)) (hs : μ' ≤ 9999*μ/10000)
    (A : Stage N n B h L r' μ' (exp (-r'/30)) R) (hl' : Term μ' L)
    (hg : 100000 ≤ R) (hb : exp 2*(n*Row.r N n)+40*log N ≤ B)
    (hB : 100000*log N ≤ h*R) (ha : a ≤ exp (-r'/30))
    (hr : r' ≤ r) (hj : o+j ≤ n) (hj' : 0 < j)
    (hd : 6*(time N n-time N (o+j))+14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r'/50) :
    Schedule N B h o R I n (exp (-r'/30)) (exp (-20*μ')) := by
  have he := exponential (-20*μ)
  have hw : Term (-r'/10) I := F.initial.weak (by linarith [A.room,A.large])
  exact A.renew hl' hg hb hB rfl ha F.stage P (F.refineRows he D hx)
    (F.paid he D hx hl hh hs) hj hj' hw ((exponential _).weak (by linarith)) hd

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree
