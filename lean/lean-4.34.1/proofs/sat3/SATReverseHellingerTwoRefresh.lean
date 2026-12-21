module

public import SATReverseHellingerLimit
@[expose] public section

/-! Odd side generations may be charged by independent leaf
replacement rather than a new determinant estimate. A fixed
independent clause child is just Bernoulli thinning. -/
noncomputable section
open Set Real
namespace Response.SATModel.ReverseReport

theorem bernRootSq_triangle_double (x y z : ℝ) :
    bernRootSq x z≤2*(bernRootSq x y+bernRootSq y z) := by
  unfold bernRootSq
  have h (a b c : ℝ) : (a-c)^2≤2*((a-b)^2+(b-c)^2) := by
    nlinarith only [sq_nonneg ((a-b)-(b-c))]
  nlinarith only [h (√x) (√y) (√z),h (√(1-x)) (√(1-y)) (√(1-z))]

theorem bernRootSq_affinity {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    bernRootSq x y=2-2*(√x*√y+√(1-x)*√(1-y)) := by
  unfold bernRootSq
  rw [sub_sq,sub_sq,Real.sq_sqrt hx.1,Real.sq_sqrt hy.1,
    Real.sq_sqrt (sub_nonneg.mpr hx.2),Real.sq_sqrt (sub_nonneg.mpr hy.2)]
  ring

theorem bernRootSq_thin {x y p : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) (hp : p∈Icc 0 1) :
    bernRootSq (p*x) (p*y)≤p*bernRootSq x y := by
  have hP (v : ℝ) (hv : v∈Icc 0 1) : p*v∈Icc 0 1 :=
    ⟨mul_nonneg hp.1 hv.1,(mul_le_of_le_one_right hp.1 hv.2).trans hp.2⟩
  rw [bernRootSq_affinity (hP _ hx) (hP _ hy),bernRootSq_affinity hx hy,
    Real.sqrt_mul hp.1,Real.sqrt_mul hp.1]
  have hPx : 0≤1-p*x := sub_nonneg.mpr (hP x hx).2
  have hPy : 0≤1-p*y := sub_nonneg.mpr (hP y hy).2
  have hZ : 1-p+p*(√(1-x)*√(1-y))≤√(1-p*x)*√(1-p*y) := by
    rw [← Real.sqrt_mul hPx]
    apply (Real.le_sqrt (add_nonneg (sub_nonneg.mpr hp.2)
      (mul_nonneg hp.1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
      (mul_nonneg hPx hPy)).mpr
    have he : (1-p*x)*(1-p*y)-(1-p+p*(√(1-x)*√(1-y)))^2 =
        (1-p)*p*(√(1-x)-√(1-y))^2 := by
      set u:=√(1-x)
      set v:=√(1-y)
      have hu : u^2=1-x := Real.sq_sqrt (sub_nonneg.mpr hx.2)
      have hv : v^2=1-y := Real.sq_sqrt (sub_nonneg.mpr hy.2)
      rw [show x=1-u^2 by rw [hu]; ring,show y=1-v^2 by rw [hv]; ring]
      ring
    exact sub_nonneg.mp (he ▸ mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hp.1) (sq_nonneg _))
  have hM : (√p*√x)*(√p*√y)=p*(√x*√y) := by
    rw [show (√p*√x)*(√p*√y)=(√p)^2*(√x*√y) by ring,Real.sq_sqrt hp.1]
  rw [hM]
  linarith only [hZ]

theorem bernRootSq_thin_nonexpansive {x y p : ℝ}
    (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) (hp : p∈Icc 0 1) :
    bernRootSq (p*x) (p*y)≤bernRootSq x y :=
  (bernRootSq_thin hx hy hp).trans (mul_le_of_le_one_left (bernRootSq_bounded hx hy).1 hp.2)

#print axioms bernRootSq_triangle_double
#print axioms bernRootSq_thin_nonexpansive
end Response.SATModel.ReverseReport

