module

public import Response.SumFree.Final.Regime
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

structure Parameters (L r μ σ : ℝ) : Prop where
  large : 1000000 ≤ μ
  size : 5000*μ ≤ r
  room : r ≤ L
  log : exp σ = L
  high : 100 ≤ σ
  low : 1000000*σ ≤ μ
  scale : 10000000000 * σ * L^2 ≤ μ^3

def index (L μ : ℝ) := ⌈2*L/μ⌉₊
def bins (L : ℝ) := ⌈10*L⌉₊

namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem left : 0 < μ := by linarith [A.large]
theorem right : 0 < L := by linarith [A.large,A.size,A.room]

theorem below : 2*L ≤ (index L μ:ℝ)*μ := by
  rw [← div_le_iff₀ A.left]
  exact Nat.le_ceil _

theorem above : (index L μ:ℝ)*μ ≤ 3*L := by
  have h : (index L μ:ℝ) ≤ 2*L/μ+1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith [A.right]) A.left.le)).le
  have hh := mul_le_mul_of_nonneg_right h A.left.le
  rw [add_mul,div_mul_cancel₀ _ A.left.ne'] at hh
  linarith [A.size,A.room,A.large]

theorem positive : 0 < index L μ := by
  by_contra! h
  have hh := A.below
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hh
  linarith [A.right]

theorem cap : (index L μ:ℝ) ≤ L := by
  apply le_of_mul_le_mul_right _ A.left
  exact A.above.trans (by nlinarith [A.right,A.large])

theorem small : Term μ L :=
  ⟨A.right.le,A.log.symm.le.trans (exp_le_exp.mpr (by linarith [A.high,A.low]))⟩

theorem simple {x : ℝ} (hx : 0 ≤ x) (he : x ≤ 100*L) : Term (2*σ) x := by
  refine ⟨hx,he.trans ?_⟩
  rw [two_mul,exp_add,A.log]
  exact mul_le_mul_of_nonneg_right (by rw [← A.log];linarith [A.high,add_one_le_exp σ]) A.right.le

theorem span : 10000000*σ*((index L μ:ℝ)+2)^2 ≤ μ := by
  have hs : ((index L μ:ℝ)+2)*μ ≤ 4*L := by linarith [A.above,A.size,A.room,A.large]
  have hl := pow_le_pow_left₀ (mul_nonneg (by positivity) A.left.le) hs 2
  apply le_of_mul_le_mul_right _ (pow_pos A.left 2)
  rw [mul_assoc (10000000*σ),← mul_pow]
  apply (mul_le_mul_of_nonneg_left hl (by linarith [A.high] : 0 ≤ 10000000*σ)).trans
  nlinarith [A.scale,mul_nonneg (show 0 ≤ σ by linarith [A.high]) (sq_nonneg L)]
end Parameters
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

theorem powTerm (h : Term E x₀) (m : ℕ) : Term (m*E) (x₀^m) := by
  refine ⟨pow_nonneg h.nonneg m,?_⟩
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ h.nonneg h.cap _

namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem total : Term (2*σ) (((2*index L μ:ℕ):ℝ)) :=
  A.simple (by positivity) (by push_cast;linarith [A.cap,A.right])

theorem bill :
    (((2*index L μ:ℕ):ℝ)+1)^2*complexity (2*index L μ) ≤ exp (100*μ) := by
  let k := index L μ
  let m : ℕ := 2*k
  have hp : (m:ℝ) = 2*(k:ℝ) := by unfold m;push_cast;rfl
  have hk : (k:ℝ) ≤ L := A.cap
  have hh : 100 ≤ L := by linarith [A.large,A.room,A.size]
  have h1 := A.simple (x := (m:ℝ)+1) (by positivity) (by linarith)
  have h2 := A.simple (x := 1+3*(m:ℝ)) (by positivity) (by linarith)
  have h3 := A.simple (x := 6*m+6) (by positivity) (by linarith)
  apply ((h1.sq.mul (h2.mul (powTerm h3 m))).weak _).cap
  have hs : 10000000*σ*((k:ℝ)+2)^2 ≤ μ := A.span
  rw [hp]
  have ho : 0 ≤ σ := by linarith [A.high]
  nlinarith [mul_nonneg ho (sq_nonneg (k:ℝ)),mul_nonneg ho (Nat.cast_nonneg k)]

theorem order : Order L r μ (index L μ) := by
  refine ⟨A.positive,A.total.weak (by linarith [A.high,A.low]),?_,A.bill⟩
  unfold lossRate
  push_cast
  have hl := A.right
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left A.size (Nat.cast_nonneg (index L μ)),
    A.room,A.below]

theorem top : (bins L:ℝ) ≤ 10*L+1 :=
  (Nat.ceil_lt_add_one (by linarith [A.right])).le

omit A in
theorem start : 10*L ≤ (bins L:ℝ) := Nat.le_ceil _

theorem root {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    Term μ ((N:ℝ)^(((index L μ+2:ℕ):ℝ)⁻¹)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [rpow_def_of_pos hp,hn,← div_eq_mul_inv]
  apply (exponential _).weak
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith [A.below,A.left]

end Parameters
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
namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem xi :
    (4*(2:ℝ))^(index L μ) * cutoffPrice μ (index L μ)^2 ≤
      exp (-5*σ)^(index L μ + 2) := by
  let k := index L μ
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.positive
  have hu : (4*(2:ℝ)) ≤ exp σ := by linarith [A.high,add_one_le_exp σ]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu _)
    (sq_nonneg _)).trans
  unfold cutoffPrice
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  change (k:ℝ)*σ + 2*(-(μ/1000000)/(2*k)) ≤ ((k:ℝ)+2)*(-5*σ)
  field_simp
  have hs : 10000000*σ*((k:ℝ)+2)^2 ≤ μ := A.span
  have hh : 0 ≤ σ := by linarith [A.high]
  nlinarith [mul_nonneg hh (sq_nonneg (k:ℝ)),mul_nonneg hh hk.le]

theorem layers {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    3 * (N:ℝ)^(((index L μ+2:ℕ):ℝ)⁻¹) ≤ 2^(bins L) * exp (-5*σ) := by
  have hle : exp (1/2) ≤ 2 := by
    linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  apply (mul_le_mul (by linarith [A.high,add_one_le_exp σ] : (3:ℝ) ≤ exp σ)
    (A.root hn).cap (A.root hn).nonneg (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le hle _) (exp_pos _).le)
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [start (L := L),A.size,A.room,A.low,A.high]

def levels {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    Levels N (index L μ) 2 (cutoffPrice μ (index L μ)) where
  levels := bins L
  ξ := exp (-5*σ)
  scale := (exp_pos _).le
  small := A.xi
  volume := A.layers hn

theorem mixing : (2*(2:ℝ)+bins L)*exp (-5*σ) ≤ 1/μ := by
  have h1 := A.simple (x := 2*2+bins L) (by positivity)
    (by linarith [A.top,A.size,A.room,A.large])
  have h2 := A.simple A.left.le (by linarith [A.size,A.room,A.large])
  rw [le_div_iff₀ A.left]
  exact ((h1.mul (exponential _)).mul h2).cap.trans
    (exp_le_one_iff.mpr (by linarith [A.high]))
end Parameters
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
namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem weighting : 48*μ^2 ≤ exp (μ/100000) := by
  have ht : Term σ μ := ⟨A.left.le,by rw [A.log];linarith [A.size,A.room,A.large]⟩
  have hs : Term σ 48 := ⟨by norm_num,by linarith [A.high,add_one_le_exp σ]⟩
  exact ((hs.mul ht.sq).weak (by linarith [A.low,A.high])).cap

theorem step (P : Schedule N B h o R I (o+j) a (exp (-20*μ)))
    (F : Stage N (o+j) B h L r μ a R) (ho : √(N:ℝ) ≤ o)
    (hF : ((o+j:ℕ):ℝ)/√(N:ℝ) ≤ μ)
    (hm : Term (-100*μ) a) (hi : Term (-r/5) I)
    {r' μ' : ℝ} (A' : Parameters L r' μ' σ)
    (hs : μ' ≤ 9999*μ/10000)
    (Z : Stage N n B h L r' μ' (exp (-r'/30)) R)
    (hg : 100000 ≤ R) (hb : exp 2*(n*Row.r N n)+40*Real.log N ≤ B)
    (hB : 100000*Real.log N ≤ h*R) (ha : a ≤ exp (-r'/30))
    (hr : r' ≤ r) (hj : o+j ≤ n) (hj' : 0 < j)
    (hd : 6*(time N n-time N (o+j))+14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r'/50) :
    Schedule N B h o R I n (exp (-r'/30)) (exp (-20*μ')) := by
  have H : Base N o j B h L r μ a R I (index L μ) (index L μ) :=
    ⟨F,ho,hF,A.large,hm,hi,A.order,A.root F.volume⟩
  exact H.advance P (A.levels F.volume) A.mixing A.small A.weighting hs Z A'.small
    hg hb hB ha hr hj hj' hd

end Parameters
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

def distance (N : ℕ) (L : ℝ) (n : ℕ) := L - 3*time N n
def margin (N : ℕ) (L : ℝ) (n : ℕ) := distance N L n/5000
def origin (N : ℕ) := ⌈√(N:ℝ)⌉₊
def tolerance (N : ℕ) (L : ℝ) (n : ℕ) :=
  if 999*L/1000 ≤ distance N L n then exp (-L/5) else exp (-distance N L n/30)
def limit (L : ℝ) := ⌈1000000*L⌉₊

structure Horizon (N : ℕ) (L R σ : ℝ) : Prop where
  logN : Real.log N = 2*L
  scale : Parameters L R (R/5000) σ

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

omit [NeZero N] in
theorem large : 1000000 ≤ L := by linarith [H.scale.large,H.scale.room]

omit [NeZero N] in
theorem growth : 100000 ≤ R := by linarith [H.scale.large]

omit [NeZero N] in
theorem param (hr : R ≤ distance N L n) :
    Parameters L (distance N L n) (margin N L n) σ := by
  have h : R/5000 ≤ margin N L n := by unfold margin;linarith
  refine ⟨H.scale.large.trans h,by unfold margin;linarith,?_,H.scale.log,
    H.scale.high,H.scale.low.trans h,H.scale.scale.trans (pow_le_pow_left₀ ?_ h _)⟩
  · unfold distance
    exact sub_le_self _ (by unfold time;positivity)
  linarith [H.scale.large]

omit [NeZero N] in
theorem root_small : √L ≤ R/5000 := by
  let z := R/5000
  have hp : 0 < z := by unfold z;linarith [H.scale.large]
  have hl : 0 < L := H.scale.right
  have hh : z ≤ L := by unfold z;linarith [H.scale.large,H.scale.room]
  have hs : 10000000000*σ*L^2 ≤ z^3 := H.scale.scale
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp.le,?_⟩
  apply le_of_mul_le_mul_left _ hl
  change L*L ≤ L*z^2
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg z),
    mul_le_mul_of_nonneg_right H.scale.high (sq_nonneg L)]

theorem ratio (hr : R ≤ distance N L n) :
    ((n:ℝ)/√(N:ℝ))^2 ≤ L := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : 0 ≤ distance N L n := by linarith [H.growth]
  rw [div_pow,sq_sqrt hn.le]
  unfold distance time at hh
  field_simp at hh ⊢
  nlinarith

theorem count (hr : R ≤ distance N L n) :
    (n:ℝ)/√(N:ℝ) ≤ R/5000 := by
  exact (Real.le_sqrt_of_sq_le (H.ratio hr)).trans H.root_small

end Horizon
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
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

omit [NeZero N] in
theorem cap (hr : R ≤ distance N L n) : Term (margin N L n) (limit L:ℝ) := by
  have hp := H.param hr
  have hm := H.large
  have ht : (limit L:ℝ) ≤ 1000000*L+1 := (Nat.ceil_lt_add_one (by linarith)).le
  refine ⟨by positivity,ht.trans ?_⟩
  have hl : 1000001 ≤ exp σ * exp σ * exp σ * exp σ := by
    rw [H.scale.log];nlinarith [show 1000000^2 ≤ L^2 from pow_le_pow_left₀ (by norm_num) hm 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) hm 4]
  have hu : 1000000*L+1 ≤ 1000001*L := by linarith
  apply (hu.trans (mul_le_mul_of_nonneg_right hl H.scale.right.le)).trans
  rw [← H.scale.log,← exp_add,← exp_add,← exp_add,← exp_add]
  exact exp_le_exp.mpr (by rw [H.scale.log];linarith [hp.low,hp.high])

omit [NeZero N] in
theorem order : 100000*log N ≤ limit L*R := by
  have hp := (Nat.le_ceil (1000000*L))
  change 1000000*L ≤ (limit L:ℝ) at hp
  nlinarith [H.logN,H.growth,H.large]

theorem rep (hr : R ≤ distance N L n) :
    exp 2*(n*Row.r N n)+40*log N ≤ limit L := by
  have he : exp 2 ≤ 16 := by
    have ha : exp (1/2) ≤ 2 := by linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    have ht := pow_le_pow_left₀ (exp_pos _).le ha 4
    rw [← exp_natCast_mul] at ht
    norm_num at ht
    exact ht
  have hl : (n:ℝ)/√(N:ℝ) ≤ L := (H.count hr).trans
    (by linarith [H.scale.room,H.scale.large])
  have hh : n*Row.r N n ≤ 4*L := by
    unfold Row.r
    rw [show (n:ℝ)*((3*n/√(N:ℝ)+1)/√(N:ℝ)) =
      3*((n:ℝ)/√(N:ℝ))^2+n/√(N:ℝ) by ring]
    linarith [H.ratio hr]
  have hu := mul_le_mul he hh (by unfold Row.r;positivity) (by norm_num)
  exact (show exp 2*(n*Row.r N n)+40*log N ≤ 1000000*L by
    linarith [H.logN,H.large]).trans (Nat.le_ceil _)

end Horizon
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
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem num : (N:ℝ) = exp (2*L) := by
  rw [← H.logN,exp_log (by exact_mod_cast NeZero.pos N : 0 < (N:ℝ))]

theorem sqr : √(N:ℝ) = exp L := by
  rw [H.num,two_mul,exp_add,sqrt_mul_self (exp_pos _).le]

theorem endTime (hr : R ≤ distance N L n) :
    (n:ℝ)/√(N:ℝ) ≤ margin N L n :=
  (H.count hr).trans (by unfold margin;linarith)

theorem length (hr : R ≤ distance N L n) : Term (L+margin N L n) (n:ℝ) := by
  have hh := H.endTime hr
  rw [H.sqr,div_le_iff₀ (exp_pos _)] at hh
  refine ⟨by positivity,hh.trans ?_⟩
  rw [exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (margin N L n)]) (exp_pos _).le

theorem horizon (hr : R ≤ distance N L n) : n ≤ N := by
  have hp := H.param hr
  have hm := (H.length hr).weak (show L+margin N L n ≤ 2*L by
    linarith [hp.room,hp.size,hp.large])
  exact_mod_cast hm.cap.trans H.num.ge

theorem stage (hr : R ≤ distance N L n) (ha : 0 ≤ a) (he : a ≤ 1) :
    Stage N n (limit L) (limit L) L (distance N L n) (margin N L n) a R :=
  ⟨by linarith [(H.param hr).large],(H.param hr).size,by unfold margin;linarith,H.logN,ha,he,
    H.length hr,le_rfl,H.cap hr,H.cap hr⟩

omit [NeZero N] in
theorem toleranceCost (hr : R ≤ distance N L n) :
    Term (-100*margin N L n) (tolerance N L n) := by
  have hp := H.param hr
  unfold tolerance
  split <;> exact (exponential _).weak (by linarith [hp.room,hp.size,hp.large])

theorem period (hr : R ≤ distance N L n) :
    Stage N n (limit L) (limit L) L (distance N L n) (margin N L n) (tolerance N L n) R := by
  have ht := H.toleranceCost hr
  exact H.stage hr ht.nonneg (ht.cap.trans (exp_le_one_iff.mpr (by linarith [(H.param hr).large])))

end Horizon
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
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem origin_size (ht : distance N L n ≤ 9999*L/10000) : origin N < n := by
  by_contra! hn
  have h0 : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ho : 1 ≤ √(N:ℝ) := one_le_sqrt.mpr (by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
  have hb : (origin N:ℝ) ≤ √(N:ℝ)+1 := (Nat.ceil_lt_add_one (sqrt_nonneg _)).le
  have h1 : (n:ℝ) ≤ 2*√(N:ℝ) := by linarith [show (n:ℝ) ≤ origin N by exact_mod_cast hn]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,sq_sqrt h0.le] at h2
  have he : time N n ≤ 2 := by
    rw [time,div_le_iff₀ (by positivity)]
    linarith
  unfold distance at ht
  linarith [H.large]

theorem previous (hr : R ≤ distance N L n) (ht : distance N L n < 999*L/1000) :
    ∃ m < n, 10002*distance N L n/10000 ≤ distance N L m ∧
      distance N L m ≤ 10003*distance N L n/10000 := by
  let x := 10002*distance N L n/10000
  have hx : distance N L n < x := by unfold x;linarith [H.growth]
  have hh : x < L := by unfold x;linarith [H.large]
  have he : ∃ i, distance N L i < x := ⟨n,hx⟩
  have hp := Nat.find_spec he
  have hm : Nat.find he ≤ n := Nat.find_min' he hx
  have hn : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,show distance N L 0 = L by simp [distance,time]] at hp
    linarith
  let m := Nat.find he - 1
  have h1 : m < Nat.find he := by unfold m;omega
  have h2 : m+1 = Nat.find he := by unfold m;omega
  refine ⟨m,h1.trans_le hm,le_of_not_gt (Nat.find_min he h1),?_⟩
  have h3 : m+1 ≤ N := h2.trans_le (hm.trans (H.horizon hr))
  have h4 : time N (m+1)-time N m ≤ 1 := by
    have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    have h5 : (m:ℝ)+1 ≤ N := by exact_mod_cast h3
    unfold time
    push_cast
    field_simp
    nlinarith
  rw [← h2] at hp
  have hd : distance N L m ≤ distance N L (m+1)+3 := by unfold distance;linarith
  unfold x at hp
  linarith [H.growth]
end Horizon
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

def track (N : ℕ) (L R : ℝ) (n : ℕ) :=
  Schedule N (limit L) (limit L) (origin N) R (exp (-L/5))
    n (tolerance N L n) (exp (-20*margin N L n))

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem beginTrack (hr : R ≤ distance N L n) (he : 999*L/1000 ≤ distance N L n) :
    track N L R n := by
  have A := H.param hr
  have ha : tolerance N L n = exp (-L/5) := by simp [tolerance,he]
  have hh := (H.period hr).initial A.small H.growth (H.rep hr) H.order he ha
    (show exp (-70*L) ≤ exp (-20*margin N L n) from exp_le_exp.mpr
      (by linarith [A.size,A.room,A.large])) (H.endTime hr) (origin N)
  unfold track
  rw [ha] at hh ⊢
  exact hh

theorem renewTrack (hr : R ≤ distance N L n) (he : distance N L n < 999*L/1000)
    (hj : 0 < j) (hm : origin N + j ≤ n)
    (hlo : 10002*distance N L n/10000 ≤ distance N L (origin N+j))
    (hhi : distance N L (origin N+j) ≤ 10003*distance N L n/10000)
    (h : track N L R (origin N+j)) : track N L R n := by
  let m := origin N+j
  have hh : distance N L n ≤ distance N L m := by unfold m;linarith [H.growth]
  have hR := hr.trans hh
  have A := H.param hR
  have F := H.param hr
  have ho : √(N:ℝ) ≤ origin N := Nat.le_ceil _
  have hi : Term (-distance N L m/5) (exp (-L/5)) :=
    (exponential _).weak (by linarith [A.room])
  have hs : margin N L n ≤ 9999*margin N L m/10000 := by
    unfold margin m;linarith [H.growth]
  have ha : tolerance N L m ≤ exp (-distance N L n/30) := by
    unfold tolerance
    split <;> apply exp_le_exp.mpr <;> linarith [F.room,F.size,F.large]
  have hg : exp (-distance N L n/30) = tolerance N L n := by
    simp [tolerance,not_le.mpr he]
  have hz := H.period hr
  rw [← hg] at hz
  have hd : 6*(time N n-time N m)+14*(((n-m:ℕ):ℝ)/√(N:ℝ)) ≤ distance N L n/50 := by
    have hy := (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le n m)) (show 0 ≤ √(N:ℝ) by positivity)).trans (H.count hr)
    change distance N L m ≤ _ at hhi
    unfold distance at hhi hr ⊢
    linarith [H.growth]
  unfold track
  rw [← hg]
  exact A.step h (H.period hR) ho (H.endTime hR) (H.toleranceCost hR) hi F hs
    hz H.growth (H.rep hr) H.order ha hh hm hj hd

end Horizon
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

def model (N : ℕ) (L R : ℝ) (n : ℕ) : Config :=
  ⟨limit L,limit L,origin N,R,exp (-L/5),tolerance N L n⟩

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem iteration (hr : R ≤ distance N L n) : track N L R n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ht : 999*L/1000 ≤ distance N L n
    · exact H.beginTrack hr ht
    obtain ⟨m,hm,hl,hh⟩ := H.previous hr (lt_of_not_ge ht)
    have he : origin N < m := H.origin_size (by linarith [H.large])
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he.le
    subst m
    have hn := ih (origin N+j) hm (by linarith [H.growth])
    exact H.renewTrack hr (lt_of_not_ge ht) (by omega) hm.le hl hh hn

theorem trajectory (hr : R ≤ distance N L n) :
    satisfies N n (model N L R n) (exp (-20*margin N L n)) := H.iteration hr

theorem failure (hr : R ≤ distance N L n) :
    loss ((model N L R n).guarded N) n ≤ exp (-20*margin N L n) :=
  (Schedule.build (H.trajectory hr)).bound

end Horizon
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

structure Last (N j : ℕ) (L R σ r μ : ℝ) : Prop where
  global : Horizon N L R σ
  actual : r = distance N L j
  scale : μ = r/5000
  distance : R ≤ r
  tiny : 10^70 * σ * r ≤ L
  large : 10^80 ≤ σ

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem params : Parameters L r μ σ := by
  rw [Z.scale,Z.actual]
  exact Z.global.param (Z.actual ▸ Z.distance)

omit [NeZero N] in
theorem huge : 10^80 ≤ μ := by linarith [Z.params.low,Z.large]

omit [NeZero N] in
theorem short : 10^70 * r ≤ L := by nlinarith [Z.large,Z.tiny,Z.params.size,Z.params.large]

omit [NeZero N] in
theorem cutoff : tolerance N L j = exp (-r/30) := by
  rw [tolerance,← Z.actual]
  have h : ¬999*L/1000 ≤ r := by linarith [Z.short,Z.global.large]
  simp [h]

theorem phase : Stage N j (limit L) (limit L) L r μ (tolerance N L j) R := by
  rw [Z.scale,Z.actual]
  exact Z.global.period (Z.actual ▸ Z.distance)

theorem time_eq : (j:ℝ)^2 = (2/3)*(N:ℝ)*(L-r) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Z.actual,Spectral.distance,time]
  field_simp
  ring

theorem atLeast : √(N:ℝ) ≤ j := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [Z.time_eq]
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  nlinarith [mul_le_mul_of_nonneg_left
    (show 2 ≤ L-r by linarith [Z.short,Z.global.large]) hn.le]

theorem finish :
    Window N j (limit L) (limit L) j L r μ (tolerance N L j) R := by
  refine ⟨Z.phase,le_rfl,Z.atLeast,?_⟩
  rw [Z.cutoff]
  exact (exponential _).weak (by linarith [Z.params.large,Z.params.size])

theorem rho : 0 ≤ intensity N j ∧ intensity N j ≤ 1/L := by
  have hj := Z.finish.enough
  have hh : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := Z.params.right
  refine ⟨by unfold intensity;positivity,?_⟩
  unfold intensity
  rw [div_le_div_iff₀ (by positivity) hp,Z.time_eq]
  nlinarith [mul_le_mul_of_nonneg_left (show r ≤ L/2 by linarith [Z.short,Z.global.large]) hh.le]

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

def mesh (N : ℕ) := 4*N^2
def span (d : ℝ) := 3*log (1+d)/2
def rad (d : ℝ) (L : ℝ) := 4*d^2/L
def tiny (μ : ℝ) := exp (-80*μ)
def alpha (μ : ℝ) := exp (-70*μ)
def epsilon (μ : ℝ) := exp (-20*μ)

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem low : exp r ≤ norm N j := by
  have h := Z.finish.low
  rwa [← show r = L-3*time N j from Z.actual] at h

theorem high : norm N j ≤ exp (r+2*σ) := by
  have ht := Z.finish.norm_cap (Z.global.endTime
    (Z.actual ▸ Z.distance) |>.trans (by rw [margin,← Z.actual,Z.scale]))
  rw [Z.finish.width_eq,← show r = L-3*time N j from Z.actual] at ht
  rw [add_comm,exp_add]
  apply ht.trans
  exact mul_le_mul_of_nonneg_right (Z.params.simple (x := 3*μ)
    (by linarith [Z.huge]) (by linarith [Z.params.size,Z.params.room,Z.huge])).cap
    (exp_pos _).le

theorem horizon : 4 ≤ log (1+norm N j) := by
  have hd := Z.finish.box.positive
  have hh := Z.low
  rw [← exp_le_exp,exp_log (by positivity)]
  exact (exp_le_exp.mpr (show (4:ℝ) ≤ r by linarith [Z.huge,Z.params.size])).trans
    (hh.trans (by linarith))

theorem log_d : log (1+norm N j) ≤ 2*r := by
  have hd := Z.finish.box.positive
  rw [← exp_le_exp,exp_log (by positivity)]
  have h : Term (r+2*σ) (norm N j) := ⟨hd.le,Z.high⟩
  have hl : Term 0 1 := ⟨zero_le_one,by simp⟩
  exact (hl.sum h (by linarith [Z.huge,Z.params.size])
    (by linarith [Z.params.low,Z.params.size,Z.large])).cap

theorem nominal : norm N j ≤ N :=
  Z.high.trans ((exp_le_exp.mpr
    (by linarith [Z.params.low,Z.params.size,Z.short,Z.large] : r+2*σ ≤ 2*L)).trans Z.global.num.ge)

theorem mesh_small : norm N j / mesh N * exp 2 * 2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : exp 2 ≤ 2*(N:ℝ) :=
    (exp_le_exp.mpr (by linarith [Z.global.large] : (2:ℝ) ≤ 2*L)).trans
      (Z.global.num.ge.trans (by linarith))
  unfold mesh;push_cast
  field_simp
  nlinarith [mul_le_mul Z.nominal hh (exp_pos _).le hn.le]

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem grid : scalarGrid (intensity N j) (norm N j/mesh N) (mesh N) ≤ span (norm N j) := by
  have hN := NeZero.pos N
  have hm : NeZero (mesh N) := ⟨by unfold mesh;positivity⟩
  have hd := Z.finish.box.positive
  have hh : norm N j/mesh N ≤ 1/2 := by
    have h1 : norm N j/mesh N ≤ norm N j/mesh N * exp 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_exp (by norm_num))
    linarith [Z.mesh_small]
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (scalar_endpoint Z.rho.1 hd hh Z.horizon)

theorem span_bound : 0 ≤ span (norm N j) ∧ span (norm N j)+1 ≤ 4*r := by
  unfold span
  constructor <;> linarith [Z.horizon,Z.log_d,Z.huge,Z.params.size]

theorem Zsize : Term (2*σ) (span (norm N j)+1) :=
  Z.params.simple (by linarith [Z.span_bound.1]) (by linarith [Z.span_bound.2,Z.params.room,Z.global.large])

theorem inverse : Term (-r) (1/norm N j) := by
  rw [show -r = 0-r by ring]
  exact (show Term 0 1 from ⟨zero_le_one,by simp⟩).div Z.low

theorem step : Term (2*σ-r) ((span (norm N j)+1)/norm N j) :=
  Z.Zsize.div Z.low

theorem sparse : (span (norm N j)+1)/norm N j ≤ 1/4 := by
  have hh := Z.step.weak (show 2*σ-r ≤ -4 by
    linarith [Z.params.low,Z.params.size,Z.large])
  apply hh.cap.trans
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])

theorem slope : intensity N j*(2*span (norm N j)+1) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right Z.rho.2 (by linarith [Z.span_bound.1] :
    0 ≤ 2*span (norm N j)+1)).trans
  rw [one_div,inv_mul_le_iff₀ Z.params.right]
  linarith [Z.short,Z.span_bound.2,Z.params.size,Z.huge]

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem mean : norm N j ^ 2 * intensity N j = 3/2 * (exp r)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hj := Z.finish.enough
  have he : Window.width N j = exp r := by rw [Z.finish.width_eq,Z.actual];rfl
  rw [Z.finish.norm_eq,he,intensity]
  field_simp
  rw [sq_sqrt hn.le]
  ring

theorem gapH : Witness.gapH N j (tolerance N L j) (norm N j) (intensity N j) ≤
    10*tolerance N L j*(exp r)^2 := by
  let a := tolerance N L j
  have hp := Z.phase.small
  have hu := Z.finish.half
  have hq : exp a^2 ≤ 1+4*a := by
    rw [sq,← exp_add]
    linarith [exp_small (x := a+a) (by unfold a;linarith) (by unfold a;linarith)]
  have hl : 1-2*a ≤ exp (-a)^2 := by
    rw [sq,← exp_add]
    linarith [add_one_le_exp (-a + -a)]
  have hh : exp a^2 ≤ 3 := hq.trans (by unfold a;linarith)
  have h1 := mul_le_mul_of_nonneg_left hh hp
  change a * exp a^2 ≤ a*3 at h1
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h2 : (minimum N j a)^2/N = (exp r)^2 * exp (-a)^2 := by
    unfold a
    rw [Z.finish.minimum_eq,← show r = L-3*time N j from Z.actual,mul_pow,mul_pow,sq_sqrt hn.le]
    field_simp
  have h3 : (maximum N j a)^2/N = (exp r)^2 * exp a^2 := by
    unfold a
    rw [Z.finish.maximum_eq,← show r = L-3*time N j from Z.actual,mul_pow,mul_pow,sq_sqrt hn.le]
    field_simp
  have h4 : ∀ x : ℝ, 3*x^2/(2*N) = 3/2*(x^2/N) := fun _ => by ring
  rw [Witness.gapH,lowH,highH,Z.mean,h4,h4]
  change max (_ - (3/2*((minimum N j a)^2/N) - a*((maximum N j a)^2/N)))
    (3/2*((maximum N j a)^2/N) + a*((maximum N j a)^2/N) - _) ≤ 10*a*(exp r)^2
  rw [h2,h3]
  have h5 := sq_nonneg (exp r)
  have h6 := mul_le_mul_of_nonneg_right h1 h5
  have h7 := mul_le_mul_of_nonneg_right hq h5
  have h8 := mul_le_mul_of_nonneg_right hl h5
  have h9 := mul_nonneg (show 0 ≤ a from hp) h5
  apply max_le <;> linarith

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem graph : gapD N j (tolerance N L j) (norm N j) + correction (limit L) (limit L) R ≤
    norm N j*Endpoint.tiny μ := by
  have h := add_le_add Z.finish.gap Z.finish.correctionBound
  rw [← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul Z.finish.accuracy).sum (exponential _) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap)
    Z.finish.box.positive.le)

theorem triple :
    Witness.gapH N j (tolerance N L j) (norm N j) (intensity N j) +
      (54*target N j (limit L) 1 7 R+12:ℕ) + 6 ≤ norm N j^2*Endpoint.tiny μ := by
  have h1 : Term (r+10*μ) (defects N j (limit L) R) := by
    have hh := Z.phase.opposite (j := j) le_rfl
    rwa [← show r = L-3*time N j from Z.actual] at hh
  have he := (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).mul Z.finish.accuracy
  have h2 := (he.mul (exponential r).sq).sum (E := 2*r-96*μ) h1 (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
  have h3 := h2.sum (E := 2*r-80*μ) (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
  apply (add_le_add (add_le_add Z.gapH le_rfl) le_rfl).trans
  apply h3.cap.trans
  rw [sub_eq_add_neg,exp_add,Endpoint.tiny,neg_mul]
  exact mul_le_mul_of_nonneg_right (lower_sq Z.low) (exp_pos _).le

omit [NeZero N] in
theorem eta : Endpoint.tiny μ ≤ 1/L := by
  have hl : L ≤ exp (80*μ) := Z.params.small.cap.trans
    (exp_le_exp.mpr (by linarith [Z.huge]))
  unfold Endpoint.tiny
  rw [neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le Z.params.right hl

theorem boundD : 2*norm N j^2*(intensity N j+Endpoint.tiny μ) ≤ rad (norm N j) L := by
  apply (mul_le_mul_of_nonneg_left (add_le_add Z.rho.2 Z.eta)
    (by positivity : 0 ≤ 2*norm N j^2)).trans
  unfold rad
  exact le_of_eq (by ring)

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem raw : Term (r+2*σ) (norm N j) := ⟨Z.finish.box.positive.le,Z.high⟩

theorem taylor :
    (2*norm N j)*(12*((span (norm N j)+1)/norm N j)^2)
    + (rad (norm N j) L/2)*(20*((span (norm N j)+1)/norm N j)^3) ≤ alpha μ := by
  have hh : Term (2*(r+2*σ)+μ) (rad (norm N j) L/2) := by
    unfold rad
    exact (((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul Z.raw.sq).reduce (by linarith [Z.global.large] : 1 ≤ L)).reduce
      (by norm_num : (1:ℝ) ≤ 2)).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]))
  unfold alpha
  exact ((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul Z.raw).mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul Z.step.sq)).sum
    (hh.mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 20) (by norm_num)).mul (powTerm Z.step 3))) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
      (by push_cast;linarith only [Z.params.low,Z.params.size,Z.huge,Z.large])).cap

theorem bias : Endpoint.tiny μ*(span (norm N j)+1) + Endpoint.tiny μ*(span (norm N j)+1)^2 ≤ alpha μ := by
  unfold alpha Endpoint.tiny
  exact (((exponential _).mul Z.Zsize).sum ((exponential _).mul Z.Zsize.sq)
    (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap

theorem absorb : 2*alpha μ ≤
    (3*(1/μ)+3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L)*epsilon μ := by
  have hm := Z.params.left
  have hh : Term σ μ := ⟨hm.le,by rw [Z.params.log];linarith [Z.params.room,Z.params.size]⟩
  have ht : 2*alpha μ ≤ (1/μ)*epsilon μ := by
    rw [one_div,le_inv_mul_iff₀ hm]
    unfold alpha epsilon
    exact ((hh.mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _))).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap
  have hr := Z.span_bound.1
  have hl := Z.params.right
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_add_of_le_of_nonneg (by linarith [show 0 < 1/μ by positivity]) (by unfold rad;positivity)

theorem boundE : norm N j*(1+Endpoint.tiny μ) ≤ 2*norm N j := by
  have ht : Endpoint.tiny μ ≤ 1 := Z.eta.trans (by rw [div_le_iff₀ Z.params.right];linarith [Z.global.large])
  nlinarith [Z.finish.box.positive]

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

def endScale : EndScale N j (limit L) (limit L) (index L μ)
    (tolerance N L j) R (norm N j) (intensity N j) (span (norm N j))
    (base μ) (cutoffPrice μ (index L μ)) where
  L := 2
  box := Z.finish.box
  q := index L μ
  levels := Z.params.levels Z.global.logN
  η := Endpoint.tiny μ
  E := 2*norm N j
  D := rad (norm N j) L
  γ := 1/μ
  α := alpha μ
  ε := epsilon μ
  rate := by have := Z.params.left;positivity
  noise := (exp_pos _).le
  mix := Z.rho.1
  horizon := Z.span_bound.1
  slope := Z.slope
  sparse := Z.sparse
  cap := by
    have hd := Z.finish.box.positive
    have hL := Z.params.right
    unfold rad
    positivity
  error := (exp_pos _).le
  absorb := Z.absorb
  taylor := Z.taylor
  bias := Z.bias
  graph := Z.graph
  triple := Z.triple
  boundE := Z.boundE
  boundD := Z.boundD
  steps := Z.params.positive
  mixing := Z.params.mixing

theorem radBound : Z.endScale.rad ≤ 10 := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  have hh : 8*((span (norm N j)+1)/L) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith [Z.short,Z.span_bound.2,Z.params.size,Z.huge]
  have h1 : 2*norm N j*(2/norm N j) = 4 := by field_simp; ring
  have h2 : 4*((span (norm N j)+1)/norm N j^2)*(rad (norm N j) L/2) =
      8*((span (norm N j)+1)/L) := by
    unfold rad
    field_simp; ring
  have h3 : alpha μ ≤ 1 := exp_le_one_iff.mpr (by linarith [Z.huge])
  change 2*norm N j*(2/norm N j) + 4*((span (norm N j)+1)/norm N j^2)*
    (rad (norm N j) L/2)+2*alpha μ ≤ 10
  linarith

theorem cost : exp (2+Z.endScale.rad) ≤ 10^10 := by
  have hh : exp (1/2) ≤ 2 := by
    linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  apply (exp_le_exp.mpr (show 2+Z.endScale.rad ≤ (24:ℕ)*(1/2:ℝ) by
    push_cast;linarith [Z.radBound])).trans
  rw [exp_natCast_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le hh _).trans (by norm_num)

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem rate : Z.endScale.rateSum ≤ 1/10^20 := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  have hm := Z.params.left
  have he : 3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L =
      12*(span (norm N j)+1)/L := by
    unfold rad
    field_simp; ring
  have h1 : 12*(span (norm N j)+1)/L ≤ 1/10^21 := by
    rw [div_le_iff₀ hL]
    linarith [Z.short,Z.span_bound.2,Z.huge,Z.params.size]
  have h2 : 1/μ ≤ 1/10^21 := one_div_le_one_div_of_le (by norm_num) (by linarith [Z.huge])
  change 3*(1/μ) + 3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L ≤ _
  linarith

theorem response :
    (3*exp (2+Z.endScale.rad)*Z.endScale.rateSum) * span (norm N j) ≤ μ := by
  have hr := mul_le_mul_of_nonneg_left Z.rate
    (show 0 ≤ 3*exp (2+Z.endScale.rad) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z.cost
    (by norm_num : (0:ℝ) ≤ 3)) (by norm_num : (0:ℝ) ≤ 1/10^20)
  apply (mul_le_mul (hr.trans hc)
    (show span (norm N j) ≤ 4*r by linarith [Z.span_bound.2]) Z.span_bound.1 (by positivity)).trans
  linarith [Z.scale,Z.huge]

theorem radius :
    ((N:ℝ)^(((Z.endScale.q+2:ℕ):ℝ)⁻¹)+1)*
      (Z.endScale.ε*exp ((3*exp (2+Z.endScale.rad)*Z.endScale.rateSum)*span (norm N j))) ≤ 1 := by
  have hp := Z.params.root Z.global.logN
  have h1 := hp.sum (E := 2*μ) (show Term 0 1 from ⟨zero_le_one,by simp⟩)
    (by linarith [Z.huge]) (by linarith [Z.huge])
  have h2 := ((exponential (-20*μ)).mul ((exponential _).weak Z.response))
  exact (h1.mul h2).cap.trans (exp_le_one_iff.mpr (by linarith [Z.huge]))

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
def power : ℕ := 10^25
def depth (r : ℝ) := ⌈10^30*r⌉₊
def costC (d L μ : ℝ) := 2*exp (2+(2*d*(2/d) + 4*((span d+1)/d^2)*(rad d L/2)+2*alpha μ))

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem betaBound : norm N j * beta (norm N j) (mesh N) ≤ 3*r := by
  have hd := Z.finish.box.positive
  have hh : norm N j / mesh N ≤ 1 := by
    nlinarith [Z.mesh_small,one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2),
      show 0 ≤ norm N j / mesh N by positivity]
  rw [beta,mul_div_cancel₀ _ hd.ne']
  linarith [Z.log_d,Z.huge,Z.params.size]

theorem betaD : rad (norm N j) L * beta (norm N j) (mesh N) ≤ norm N j := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  rw [rad,div_mul_eq_mul_div,div_le_iff₀ hL]
  have hh : 4*(norm N j * beta (norm N j) (mesh N)) ≤ L := by
    linarith [Z.betaBound,Z.short,Z.huge,Z.params.size]
  linarith [mul_le_mul_of_nonneg_left hh hd.le]

theorem width :
    8*(2*exp (2+Z.endScale.rad))^2*(Z.endScale.E+Z.endScale.D*beta (norm N j) (mesh N))
       ≤ ((power:ℝ)+1)*norm N j := by
  have hd := Z.finish.box.positive
  have hh : Z.endScale.E+Z.endScale.D*beta (norm N j) (mesh N) ≤ 3*norm N j := by
    change 2*norm N j+rad (norm N j) L*beta (norm N j) (mesh N) ≤ _
    linarith [Z.betaD]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  unfold power
  push_cast
  linarith [pow_le_pow_left₀ (show 0 ≤ 2*exp (2+Z.endScale.rad) by positivity)
      (mul_le_mul_of_nonneg_left Z.cost (by norm_num : (0:ℝ) ≤ 2)) 2]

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
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem oneD : Term (2*r) (1+norm N j) := by
  have hd := Z.finish.box.positive
  exact ⟨by positivity,(log_le_iff_le_exp (by positivity)).mp Z.log_d⟩

theorem trunc : (1/2:ℝ)^depth r * (1+norm N j)^(power+2) ≤ 1/(16*norm N j) := by
  have hd := Z.finish.box.positive
  have hh : Term (-(1/2)) (1/2) := ⟨by norm_num,by linarith [add_one_le_exp (-(1/2))]⟩
  have ht : Term σ 16 := ⟨by norm_num,by linarith [add_one_le_exp σ,Z.large]⟩
  rw [le_div_iff₀ (by positivity)]
  refine (((powTerm hh (depth r)).mul (powTerm Z.oneD (power+2))).mul
    (ht.mul Z.raw)).cap.trans (exp_le_one_iff.mpr ?_)
  have hv : 10^30*r ≤ depth r := Nat.le_ceil _
  unfold power
  push_cast
  linarith [Z.params.size,Z.huge,Z.params.low]

theorem size : maximum N j (tolerance N L j) ≤ 2*N*exp (-3*time N j) := by
  apply Z.finish.qmax.trans
  rw [Window.width,← mul_assoc, mul_assoc (2:ℝ),mul_self_sqrt (by positivity)]

def final : FinalScale N j (index L μ) (mesh N) (depth r) (model N L R j)
    (exp (-3*time N j)) (norm N j) (base μ) (cutoffPrice μ (index L μ))
    (costC (norm N j) L μ) (exp (-20*μ)) (exp (-20*μ+μ/100000)) where
  ρ := intensity N j
  Z := span (norm N j)
  F := Z.endScale
  A := Z.finish.trace Z.params.order
  nonneg := Z.phase.small
  size := Z.size
  horizon := Z.horizon
  trace := Z.finish.trace_price (by linarith [Z.huge]) Z.params.order (exponential _)
  small := Z.mesh_small
  grid := Z.grid
  radius := Z.radius
  cost := rfl
  power := power
  width := Z.width
  trunc := Z.trunc

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree
