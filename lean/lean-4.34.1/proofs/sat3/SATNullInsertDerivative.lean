module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section

/-! The second derivative of an inserted warning moment for both orientations. -/

noncomputable section
namespace Response.SATSign
open Filter
open scoped Topology

def nullInsertDen (v p : ℝ) : ℝ := 1-p*v

def nullInsertMap (a b v p : ℝ) : ℝ := (a+b*p)/nullInsertDen v p

def nullInsertMoment (a b v x : ℝ) (s t : ℕ) (p : ℝ) : ℝ :=
  (nullInsertDen v p*(nullInsertMap a b v p)^s)*((nullInsertMap a b v x)^t/nullInsertDen v x)

def nullInsertFirst (a b v x : ℝ) (j t : ℕ) (p : ℝ) : ℝ :=
  (-v*(nullInsertMap a b v p)^(j+2)+
    ((j:ℝ)+2)*(b+a*v)/nullInsertDen v p*(nullInsertMap a b v p)^(j+1))*
    ((nullInsertMap a b v x)^t/nullInsertDen v x)

def nullInsertSecond (a b v x : ℝ) (j t : ℕ) (p : ℝ) : ℝ :=
  (((j:ℝ)+2)*((j:ℝ)+1)*(b+a*v)^2/(nullInsertDen v p)^3*(nullInsertMap a b v p)^j)*
    ((nullInsertMap a b v x)^t/nullInsertDen v x)

private theorem insertDen_hasDerivAt (v p : ℝ) :
    HasDerivAt (nullInsertDen v) (-v) p := by
  have h := HasDerivAt.sub (hasDerivAt_const p (1:ℝ)) (HasDerivAt.mul_const (hasDerivAt_id p) v)
  rw [one_mul, zero_sub] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private theorem insertMap_hasDerivAt (a b v p : ℝ) (hp : nullInsertDen v p≠0) :
    HasDerivAt (nullInsertMap a b v) ((b+a*v)/(nullInsertDen v p)^2) p := by
  have hN : HasDerivAt (fun q : ℝ => a+b*q) b p := by
    have h := HasDerivAt.add (hasDerivAt_const p a) (HasDerivAt.const_mul b (hasDerivAt_id p))
    rw [mul_one, zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hF := hN.fun_div (insertDen_hasDerivAt v p) hp
  have hEq : b*nullInsertDen v p-(a+b*p)*(-v)=b+a*v := by unfold nullInsertDen; ring
  rw [hEq] at hF
  exact hF

private theorem insertWeighted_hasDerivAt (a b v p : ℝ) (j : ℕ) (hp : nullInsertDen v p≠0) :
    HasDerivAt (fun q => nullInsertDen v q*(nullInsertMap a b v q)^(j+2))
      (-v*(nullInsertMap a b v p)^(j+2)+
        ((j:ℝ)+2)*(b+a*v)/nullInsertDen v p*(nullInsertMap a b v p)^(j+1)) p := by
  have hG := insertMap_hasDerivAt a b v p hp
  convert (insertDen_hasDerivAt v p).fun_mul (hG.fun_pow (j+2)) using 1
  simp only [Nat.cast_add, Nat.cast_two, show j+2-1=j+1 by omega]
  field_simp [hp]

private theorem insertWeighted_first_hasDerivAt (a b v p : ℝ) (j : ℕ) (hp : nullInsertDen v p≠0) :
    HasDerivAt (fun q => -v*(nullInsertMap a b v q)^(j+2)+
        ((j:ℝ)+2)*(b+a*v)/nullInsertDen v q*(nullInsertMap a b v q)^(j+1))
      (((j:ℝ)+2)*((j:ℝ)+1)*(b+a*v)^2/(nullInsertDen v p)^3*(nullInsertMap a b v p)^j) p := by
  have hG := insertMap_hasDerivAt a b v p hp
  have hQ := (hasDerivAt_const p (((j:ℝ)+2)*(b+a*v))).fun_div (insertDen_hasDerivAt v p) hp
  convert HasDerivAt.add ((hG.fun_pow (j+2)).const_mul (-v)) (hQ.fun_mul (hG.fun_pow (j+1))) using 1
  simp only [Nat.cast_add, Nat.cast_two, Nat.cast_one, Nat.add_sub_cancel,
    show j+2-1=j+1 by omega]
  field_simp [hp]
  ring

theorem nullInsertMoment_hasDerivAt (a b v x p : ℝ) (j t : ℕ) (hp : nullInsertDen v p≠0) :
    HasDerivAt (nullInsertMoment a b v x (j+2) t) (nullInsertFirst a b v x j t p) p :=
  (insertWeighted_hasDerivAt a b v p j hp).mul_const ((nullInsertMap a b v x)^t/nullInsertDen v x)

theorem nullInsertFirst_hasDerivAt (a b v x p : ℝ) (j t : ℕ) (hp : nullInsertDen v p≠0) :
    HasDerivAt (nullInsertFirst a b v x j t) (nullInsertSecond a b v x j t p) p :=
  (insertWeighted_first_hasDerivAt a b v p j hp).mul_const ((nullInsertMap a b v x)^t/nullInsertDen v x)

/-- The second derivative in the inserted report, with the inserted prior
held fixed. This identity applies to either orientation of the output. -/
theorem nullInsertMoment_deriv2 (a b v x p : ℝ) (j t : ℕ)
    (hp : nullInsertDen v p≠0) :
    deriv (deriv (nullInsertMoment a b v x (j+2) t)) p =
      (((j:ℝ)+2)*((j:ℝ)+1)*(b+a*v)^2/((nullInsertDen v p)^3*nullInsertDen v x))*
        (nullInsertMap a b v p)^j*(nullInsertMap a b v x)^t := by
  let k := (nullInsertMap a b v x)^t/nullInsertDen v x
  let F (q : ℝ) := -v*(nullInsertMap a b v q)^(j+2)+
    ((j:ℝ)+2)*(b+a*v)/nullInsertDen v q*(nullInsertMap a b v q)^(j+1)
  have hD : ContinuousAt (nullInsertDen v) p := (insertDen_hasDerivAt v p).continuousAt
  have hE : deriv (nullInsertMoment a b v x (j+2) t) =ᶠ[𝓝 p] fun q => F q*k := by
    filter_upwards [hD.eventually_ne hp] with q hq
    exact ((insertWeighted_hasDerivAt a b v q j hq).mul_const k).deriv
  rw [(((insertWeighted_first_hasDerivAt a b v p j hp).mul_const k).congr_of_eventuallyEq hE).deriv]
  unfold k
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- In the two-list scalar formula the aligned orientation has derivative
factor (1−U)(1−V). -/
theorem nullInsertPlus_deriv2 (U V x p : ℝ) (j t : ℕ) (hp : nullInsertDen V p≠0) :
    deriv (deriv (nullInsertMoment U (1-U-V) V x (j+2) t)) p =
      (((j:ℝ)+2)*((j:ℝ)+1)*((1-U)*(1-V))^2/((nullInsertDen V p)^3*nullInsertDen V x))*
        (nullInsertMap U (1-U-V) V p)^j*(nullInsertMap U (1-U-V) V x)^t := by
  rw [nullInsertMoment_deriv2 U (1-U-V) V x p j t hp,
    show 1-U-V+U*V=(1-U)*(1-V) by ring]

/-- The opposite output orientation contributes the distinct factor V(1−V). -/
theorem nullInsertMinus_deriv2 (V x p : ℝ) (j t : ℕ) (hp : nullInsertDen V p≠0) :
    deriv (deriv (nullInsertMoment V (-V) V x (j+2) t)) p =
      (((j:ℝ)+2)*((j:ℝ)+1)*(V*(1-V))^2/((nullInsertDen V p)^3*nullInsertDen V x))*
        (nullInsertMap V (-V) V p)^j*(nullInsertMap V (-V) V x)^t := by
  rw [nullInsertMoment_deriv2 V (-V) V x p j t hp,
    show -V+V*V=-(V*(1-V)) by ring, neg_sq]

end Response.SATSign
