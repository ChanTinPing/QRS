module

public import Response.ERLower.WindowUpdate
public import Response.ERLower.PoissonRange
@[expose] public section

/-! The whole finite-alphabet Poisson cavity update reduces to two scalar
bounds. Neither assumption is another channel contraction. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k : ℕ}

def lowPoissonOutput (d : ℝ) (u : Probe.Law D) (v : D → Probe.Law X)
    (p : X → Letter k) (q : D → Letter k) : ℝ :=
  ∑' j,poissonMass d j*cavityOutput u v p q j

theorem low_poisson_from_scalar (d : ℝ) (hd : 0≤d) (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (U : D → ℝ) (hc : ∀ d,meanLetter (v d) p=q d)
    (hU : ∀ d,U d∈Set.Icc (0:ℝ) 1) (hq : ∀ d a,(q d).p a=(1-U d)/(k:ℝ))
    (hk : 2≤k) (hL : 10000≤log k) (hμ : avg u U≤0.001)
    (hσ : ∀ a,avg (mixedLaw u v) (fun x => ((p x).p a)^2)≤0.0001/(k:ℝ))
    {c₁ c₂ : ℝ} (h₁ : 0≤c₁)
    (hbudget : ∀ j : ℕ,1.999*(k:ℝ)*log k≤(j:ℝ) → (j:ℝ)≤2.001*(k:ℝ)*log k →
      goodWindowPrice k j+badWindowPrice k j (avg u U)≤c₁)
    (htail : 32*(k:ℝ)*(degreeTailPrice d (floorPrice k) 0.0001 (0.0001*(2.001*(k:ℝ)*log k))+
       degreeTailPrice d (floorPrice k) (-0.0001) (-0.0001*(1.999*(k:ℝ)*log k)))≤c₂) :
    lowPoissonOutput d u v p q≤(c₁+c₂)*inputDefect u v q p := by
  let W := inputDefect u v q p
  have hW : 0≤W := Probe.nonneg _ (fun d => Probe.nonneg _ (fun x => sum_nonneg (fun _ _ => sq_nonneg _)))
  have hx : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hQ (d : D) (a : Fin k) : (q d).p a≤1/(k:ℝ) := by
    rw [hq]
    exact div_le_div_of_nonneg_right (by linarith [(hU d).1]) hx.le
  have hglobal (j : ℕ) : cavityOutput u v p q j≤(32*(k:ℝ)*W)*(floorPrice k)^j*(j:ℝ)^2 := by
    refine (full_cavity_variation u v q p hk hQ (n:=j)).trans_eq ?_
    unfold W
    ring
  have hcut (j : ℕ) (hl : 1.999*(k:ℝ)*log k≤(j:ℝ)) (hr : (j:ℝ)≤2.001*(k:ℝ)*log k) :
      cavityOutput u v p q j≤c₁*W := by
    cases j with
    | zero =>
      have H := scale_log_lower hk hL
      norm_num at hl
      nlinarith only [hl,H]
    | succ n =>
      have h := true_fixed_window (n:=n) u v q p U hc hU hq hk hL
        (by simpa only [Nat.cast_succ] using hl) (by simpa only [Nat.cast_succ] using hr) hμ hσ
      exact h.trans (mul_le_mul_of_nonneg_right (hbudget (n+1) hl hr) hW)
  have h := poisson_window_bound hd (floorPrice_nn k)
    (show 0≤32*(k:ℝ)*W by positivity) (mul_nonneg h₁ hW)
    0.0001 (1.999*(k:ℝ)*log k) (2.001*(k:ℝ)*log k) (by norm_num)
    (cavityOutput u v p q) (cavityOutput_nn u v p q) hglobal hcut
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_right htail hW
  unfold W at *
  linarith only [h']

theorem low_stationary_zero (F H V c : ℝ) (hV : 0≤V) (h : H≤V) (hc₁ : 0≤c) (hc₂ : c<1)
    (hstate : F=V) (hbound : F≤c*H) : V=0 := by
  have m := mul_le_mul_of_nonneg_left h hc₁
  rw [hstate] at hbound
  by_contra hn
  have hv' : 0<V := lt_of_le_of_ne hV (Ne.symm hn)
  have hh := mul_lt_mul_of_pos_right hc₂ hv'
  linarith only [m,hbound,hh]

end Response.ERLower

#print axioms Response.ERLower.low_poisson_from_scalar
#print axioms Response.ERLower.low_stationary_zero
