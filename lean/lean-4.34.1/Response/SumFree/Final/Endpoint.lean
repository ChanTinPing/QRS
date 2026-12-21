module

public import Response.SumFree.Final.Spectral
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
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem lengths : ((2*level (depth r):ℕ):ℝ) ≤ 10^33*r := by
  have hr : 0 ≤ r := by linarith [Z.huge,Z.params.size]
  have hl : (depth r:ℝ) < 10^30*r+1 := Nat.ceil_lt_add_one (by positivity)
  unfold level lengthCap
  push_cast
  linarith [Z.huge,Z.params.size]

omit [NeZero N] in
theorem levels : Term (2*σ) ((2*level (depth r):ℕ):ℝ) := by
  have hl : 10^33 ≤ exp σ := by linarith [Z.large,add_one_le_exp σ]
  refine ⟨by positivity,Z.lengths.trans ?_⟩
  rw [two_mul,exp_add,Z.params.log]
  rw [Z.params.log] at hl
  exact mul_le_mul hl Z.params.room (by linarith [Z.huge,Z.params.size]) Z.params.right.le

omit [NeZero N] in
theorem exponent : r = L-3*time N j := Z.actual

theorem count : Term (L+σ) (j:ℝ) := by
  have hh := Z.global.endTime (Z.actual ▸ Z.distance)
  rw [Z.global.sqr,div_le_iff₀ (exp_pos _),margin,← Z.actual,← Z.scale] at hh
  refine ⟨by positivity,hh.trans ?_⟩
  rw [exp_add,Z.params.log,mul_comm (exp L)]
  exact mul_le_mul_of_nonneg_right (by linarith [Z.params.size,Z.params.room,Z.huge]) (exp_pos _).le

theorem inflated {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    -log N+tolerance N L j+3*k*((j:ℝ)/N) ≤ -2*L+1 := by
  have he := (Z.phase.ν Z.finish.accuracy hk).cap.trans
    (exp_le_one_iff.mpr (by linarith [Z.huge]))
  rw [Z.global.logN]
  linarith

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem cylinder :
    Cylinder N j (depth r) (model N L R j) (norm N j) (exp (2*σ)) := by
  have hh := Z.inflated (Z.levels.weak (by linarith [Z.params.low,Z.large]))
  change inflation N j (depth r) (model N L R j) ≤ -2*L+1 at hh
  have hs : 1 ≤ exp (2*σ) := one_le_exp_iff.mpr (by linarith [Z.large])
  refine ⟨?_,hs,?_,?_,?_⟩
  · unfold affordable model
    dsimp
    have hf := Z.inflated (k := 8) (by push_cast; exact (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).weak (by linarith [Z.huge]))
    exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_one_iff.mpr (by push_cast at *;linarith [Z.exponent,Z.params.low,Z.params.size,Z.huge]))
  · exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_one_iff.mpr (by linarith [Z.exponent,Z.params.low,Z.params.size,Z.huge,Z.short]))
  · rw [Z.global.sqr,← exp_sub]
    exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_exp.mpr (by linarith [Z.large]))
  · have hs' : 0 < √(N:ℝ) := by rw [Z.global.sqr];exact exp_pos _
    have hp := Z.finish.box.positive
    rw [div_le_div_iff₀ hp hs']
    apply le_trans _ (le_mul_of_one_le_left hp.le hs)
    unfold norm d
    rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (by linarith [Z.atLeast]) (exp_pos _).le

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem cn {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 10^40) : Term σ x :=
  ⟨hx,by linarith [Z.large,add_one_le_exp σ]⟩

theorem err {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    j*orbitError N j k (limit L) (tolerance N L j) (overlap (limit L) R) ≤ 1 :=
  (Z.phase.cumulative Z.finish.accuracy hk le_rfl).cap.trans (exp_le_one_iff.mpr (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))

theorem anomaly : Term (7*L/10) (anomalyPrice N j (model N L R j)) := by
  have he := Z.err (k := 8) (by push_cast;exact (Z.cn (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))
  let x := j*orbitError N j 8 (limit L) (tolerance N L j) (overlap (limit L) R)
  have hn : Term (2*L) (N:ℝ) := natural Z.global.num.le
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-4*time N j)).weak
    (show x-4*time N j ≤ 1-4*time N j from sub_le_sub he le_rfl))
  have hb := (Z.cn (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-5*time N j)).weak
    (sub_le_sub he le_rfl)))
  have hc := hn.mul ((Z.cn (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-10*time N j)).weak
    (sub_le_sub he le_rfl))))
  have hh := (ha.sum hb (E := -133*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])).sum hc
    (E := -132*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact (Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).sum (hn.mul hh) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem volume : ((2*level (depth r):ℕ):ℝ)*σ ≤ L/10^30 := by
  have hh := mul_le_mul_of_nonneg_right Z.lengths (by linarith [Z.large] : 0 ≤ σ)
  linarith [Z.tiny,Z.params.right]

omit [NeZero N] in
theorem moderate {i : ℕ} (hi : i ≤ 2*level (depth r)) : Term (2*σ) (i:ℝ) :=
  natural (le_trans (by exact_mod_cast hi) Z.levels.cap)

omit [NeZero N] in
theorem many {i : ℕ} (hi : i ≤ 2*level (depth r)) : (i:ℝ)*σ ≤ L/10^30 :=
  (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ ((2*level (depth r):ℕ):ℝ) by exact_mod_cast hi)
    (by linarith [Z.large])).trans Z.volume

theorem batchPremium : Term (6*σ)
    (Generate.premium (norm N j) (costC (norm N j) L μ) (mesh N)) := by
  have hd := Z.finish.box.positive
  have hC : Term σ (costC (norm N j) L μ) := by
    change Term σ (2*exp (2+Z.endScale.rad))
    exact ⟨by positivity,by linarith [Z.cost,Z.large,add_one_le_exp σ]⟩
  have hb : Term (2*σ) (1+beta (norm N j) (mesh N)*norm N j) := by
    rw [mul_comm (beta _ _)]
    refine ⟨add_nonneg zero_le_one (mul_nonneg hd.le (beta_nonneg hd _)),?_⟩
    have hh : 4*L ≤ exp (2*σ) := by
      rw [two_mul,exp_add,Z.params.log]
      exact mul_le_mul_of_nonneg_right (by linarith [Z.params.room,Z.huge,Z.params.size]) Z.params.right.le
    linarith [Z.betaBound,Z.params.room,Z.params.size,Z.huge]
  exact (((Z.cn (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul hC.sq).mul hb).weak (by linarith only [Z.large])

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem batch :
    Term (L/100) (Generate.batchRate (level (depth r)) (lengthCap (depth r)) (mesh N)
      (norm N j) (costC (norm N j) L μ) (exp (2*σ)) (errorCost N j (depth r) (model N L R j))) := by
  have h1 : level (depth r) ≤ 2*level (depth r) := by omega
  have h2 : lengthCap (depth r)+1 ≤ 2*level (depth r) := by unfold level;omega
  have hh := Z.moderate h1
  have he : Term 1 (exp (errorCost N j (depth r) (model N L R j))) :=
    (exponential _).weak (Z.err (Z.levels.weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])))
  have ht := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum (Z.batchPremium.mul (powTerm hh 3)) (E := 13*σ) (by linarith only [Z.large])
    (by push_cast; linarith [Z.large]))
  have hu := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum ((Z.cn (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hh.sq) (E := 6*σ) (by linarith only [Z.large]) (by linarith only [Z.large])).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (exponential (2*σ)))
  have hv := hh.sum (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (E := 3*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact ((powTerm ht (lengthCap (depth r)+1)).mul (hv.mul ((powTerm hu (level (depth r))).mul he))).weak
    (by linarith [Z.many h1,Z.many h2,Z.large,Z.params.low,Z.params.size,Z.short])

omit [NeZero N] in
theorem arm : Term σ ((power:ℝ)+1) := Z.cn (by positivity) (by unfold power;norm_num)



end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem paid : Term (3*L/4) (allowance N j (mesh N) (depth r) (model N L R j)
      (norm N j) (costC (norm N j) L μ) (power+1) (exp (2*σ))) := by
  have hi : lengthCap (depth r) ≤ 2*level (depth r) := by unfold level;omega
  have hh := Z.moderate hi
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul Z.arm
  have hz := (ha.mul Z.anomaly).sum (hh.mul Z.batch) (E := 71*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  have hc := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum ha (E := 3*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact ((hh.mul (powTerm hc (lengthCap (depth r)))).mul hz).weak
    (by linarith [Z.many hi,Z.params.low,Z.params.size,Z.huge,Z.short])

theorem factor : Term (L/100) (Walk.rate (norm N j) (power+1) (depth r)) := by
  have hi : depth r+1+1 ≤ 2*level (depth r) := by unfold level lengthCap;omega
  have hc := (Z.moderate (i := depth r+1) (by omega)).mul (Z.moderate hi)
  have hb : Term (15*r) (premium (norm N j)) :=
    ((powTerm Z.oneD 3).mul (powTerm Z.raw 4)).weak
      (by push_cast;linarith [Z.params.low,Z.params.size,Z.huge])
  have hp := ((Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hb.sq).mul hc
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  have hm := hp.sum (hb.mul (Z.arm.sum (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large]))) (E := 32*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  have hn := ((ha.mul hm).sum hp (E := 34*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])).sum Z.raw.sq
    (E := 35*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact (ha.mul (powTerm Z.raw 6)).sum hn
    (by push_cast; linarith [Z.short,Z.params.low,Z.params.size,Z.huge]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem mult_bound :
    Term (-(9*L/10)) (Transport.multiplier (norm N j) (power+1) (minimum N j (tolerance N L j)) (depth r)) := by
  have hm : exp L ≤ minimum N j (tolerance N L j) := by
    rw [minimum,Z.global.logN,exp_le_exp]
    linarith [Z.phase.loose,Z.exponent,Z.params.size,Z.huge]
  have hi : depth r ≤ 2*level (depth r) := by unfold level lengthCap;omega
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact (((powTerm Z.oneD 3).mul (powTerm ha (depth r))).div hm).weak
    (by push_cast;linarith [Z.many hi,Z.short,Z.params.size,Z.huge])

theorem total :
    scalar N j (mesh N) (depth r) (model N L R j) (norm N j)
      (costC (norm N j) L μ) (power+1) (exp (2*σ)) ≤ 1/(16*norm N j) := by
  have hd := Z.finish.box.positive
  rw [le_div_iff₀ (by positivity)]
  have ha := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])).mul Z.anomaly
  have hb := ha.sum (Z.factor.mul Z.paid) (E := 8*L/10) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact ((Z.mult_bound.mul hb).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul Z.raw)).cap.trans
    (exp_le_one_iff.mpr (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))

end Last
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

def size (i : ℕ) := 2*(i+1)
instance (i : ℕ) : NeZero (size i) := ⟨by unfold size;omega⟩
def lambda (i : ℕ) := log (2*parameter i)/2
def tau (i : ℕ) := log (lambda i)
def gap (i : ℕ) := lambda i / tau i ^2
def last (i : ℕ) := Response.SumFree.cutoff gap i
def rem (i : ℕ) := distance (size i) (lambda i) (last i)
def amount (i : ℕ) := rem i/5000

theorem size_eq (i : ℕ) : (size i : ℝ) = 2*parameter i := by
  unfold size parameter
  push_cast
  ring

theorem top : Tendsto (fun i => 2*parameter i) atTop atTop :=
  parameter_top.const_mul_atTop (by norm_num : (0:ℝ) < 2)

theorem lambda_top : Tendsto lambda atTop atTop :=
  (tendsto_log_atTop.comp top).atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem tau_top : Tendsto tau atTop atTop := tendsto_log_atTop.comp lambda_top

theorem negligible : Tendsto (fun i => gap i/log (parameter i)) atTop (nhds 0) := by
  have hh := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_log_atTop.comp parameter_top)
  have ht := ((hh.add_const 1).div_const 2).div_atTop (tau_top.atTop_mul_atTop₀ tau_top)
  apply ht.congr'
  filter_upwards [parameter_top.eventually (eventually_gt_atTop 1)] with i h
  change (log 2/log (parameter i)+1)/2/(tau i * tau i) = gap i/log (parameter i)
  have hp := log_pos h
  rw [← sq,gap,lambda,log_mul (by norm_num) (by linarith : parameter i ≠ 0),div_right_comm _ (tau i^2)]
  congr 1
  field_simp
end Sequence
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

theorem existScale : ∀ᶠ i in atTop, Horizon (size i) (lambda i) (gap i) (tau i) ∧
    10^80 ≤ tau i := by
  filter_upwards [tau_top.eventually (eventually_ge_atTop (10^80)),
    lambda_top.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_exp_div_pow_atTop 7).comp tau_top).eventually (eventually_ge_atTop (10^30))]
    with i hσ hl hx
  have he : exp (tau i) = lambda i := exp_log hl
  have hs : 1 ≤ tau i := by linarith
  have hp : 0 < tau i := by linarith
  change 10^30 ≤ exp (tau i)/tau i^7 at hx
  rw [he,le_div_iff₀ (by positivity)] at hx
  have hr : 10^30*tau i ≤ gap i := by
    rw [gap,le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ hs (by decide : (3:ℕ) ≤ 7)]
  refine ⟨⟨?_,⟨by linarith,by linarith,?_,he,by linarith,by linarith,?_⟩⟩,hσ⟩
  · rw [size_eq,lambda]
    ring
  · exact div_le_self hl.le (one_le_pow₀ hs)
  · unfold gap


    field_simp
    linarith only [hx,hl]

end Sequence
end Endpoint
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
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

theorem rounded (H : Horizon (size i) (lambda i) (gap i) (tau i)) :
    gap i ≤ rem i ∧ rem i ≤ gap i+5 := by
  have hp : 0 < parameter i := by unfold parameter;positivity
  have hn : 0 < (size i:ℝ) := by rw [size_eq];positivity
  have hl : 0 ≤ lambda i-gap i := sub_nonneg.mpr H.scale.room
  have hz : (cutoffReal gap i)^2 = (2*(size i:ℝ)/3)*(lambda i-gap i) := by
    have hq : 0 ≤ 4*parameter i/3*(lambda i-gap i) := by positivity
    unfold lambda at hq
    rw [cutoffReal,sq_sqrt hq,size_eq,lambda]
    ring
  have hr : 0 ≤ cutoffReal gap i := sqrt_nonneg _
  have ha : (last i:ℝ) ≤ cutoffReal gap i := Nat.floor_le hr
  have hs : (last i:ℝ)^2 ≤ (2*(size i:ℝ)/3)*(lambda i-gap i) :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans hz.le
  have hb : gap i ≤ rem i := by
    unfold rem distance time
    field_simp
    linarith
  have ht : cutoffReal gap i < (last i:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := pow_le_pow_left₀ hr ht.le 2
  rw [hz] at hh
  have hw : (last i:ℝ) ≤ size i := by exact_mod_cast H.horizon hb
  have hu : 1 ≤ (size i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos (size i))
  refine ⟨hb,?_⟩
  unfold rem distance time
  field_simp
  linarith


theorem terminal : ∀ᶠ i in atTop,
    Last (size i) (last i) (lambda i) (gap i) (tau i) (rem i) (amount i) ∧
    log (1+norm (size i) (last i)) ≤ 2*gap i := by
  filter_upwards [existScale] with i h
  obtain ⟨H,hs⟩ := h
  obtain ⟨hr,hu⟩ := rounded H
  have hp : 0 < tau i := by linarith
  have hg : 1000000*tau i ≤ gap i/5000 := H.scale.low
  have hv : rem i ≤ 2*gap i := by linarith
  have hh : 10^70*tau i*rem i ≤ lambda i := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    rw [gap]
    have hl := H.scale.right
    field_simp
    linarith only [hs]
  let Z : Last (size i) (last i) (lambda i) (gap i) (tau i) (rem i) (amount i) :=
    ⟨H,rfl,rfl,hr,hh,hs⟩
  refine ⟨Z,?_⟩
  have hd := Z.finish.box.positive
  apply (log_le_iff_le_exp (by positivity)).mpr
  have ht : Term 0 1 := ⟨zero_le_one,by simp⟩
  exact (ht.sum Z.raw (E := 2*gap i) (by linarith) (by linarith)).cap

theorem growing : Tendsto amount atTop atTop := by
  apply tendsto_atTop_mono' _ _ tau_top
  filter_upwards [terminal] with i h
  linarith [h.1.params.low,h.1.large]


def price (i : ℕ) := exp (-20*amount i)
def error (i : ℕ) := exp (-20*amount i+amount i/100000)
def probability (i : ℕ) := exp (-3*time (size i) (last i))
def degree (i : ℕ) := norm (size i) (last i)
def U (i : ℕ) := model (size i) (lambda i) (gap i) (last i)
def order (i : ℕ) := index (lambda i) (amount i)

theorem price_zero : Tendsto price atTop (nhds 0) :=
  tendsto_exp_atBot.comp (growing.const_mul_atTop_of_neg (by norm_num : (-20:ℝ) < 0))

theorem error_zero : Tendsto error atTop (nhds 0) := by
  have ht := tendsto_exp_atBot.comp
    (growing.const_mul_atTop_of_neg (by norm_num : (-20+1/100000:ℝ) < 0))
  apply ht.congr
  intro i
  change exp ((-20+1/100000)*amount i) = _
  unfold error
  congr 1
  ring

end Sequence
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree
