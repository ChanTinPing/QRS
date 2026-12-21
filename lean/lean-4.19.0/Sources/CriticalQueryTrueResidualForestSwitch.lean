module

public import CriticalQueryTrueResidualForestAffinity
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Reversible finite shared-exterior energy comparison. The exterior
marginal can vary with the proposal pair and with direction; only the
common indexing and symmetric clipped error are required. In the
forest application, Poincaré and the local errors are separate inputs. -/
theorem forest_eventTV_of_shared_switch
    (p q : FiniteLaw α) (hq : ∀ x,0<q.mass x) (K : α→α→ℝ) (M : ℝ)
    (hK : ∀ x y,0≤K x y) (hM : 0≤M)
    (hRev : ∀ x y,q.mass x*K x y=q.mass y*K y x)
    (hPoincare : ∀ f : α→ℝ, finiteVariance q f≤
      (M/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2)
    (a err : α→α→β→ℝ)
    (hA : ∀ x y z,0≤a x y z)
    (hMarg : ∀ x y,∑ z,a x y z=p.mass x/q.mass x)
    (hSym : ∀ x y z,err x y z=err y x z)
    (hLoc : ∀ x y z,(√(a x y z)-√(a y x z))^2≤(a x y z+a y x z)*err x y z) :
    EventTVBound p.mass q.mass
      (√(2*M*(∑ x,∑ y, q.mass x*K x y*(∑ z,a x y z*err x y z)))) := by
  classical
  let f := rootLikelihood p q
  let W x y := q.mass x*K x y
  let E x y := ∑ z,a x y z*err x y z
  let B := ∑ x,∑ y,W x y*E x y
  have hLocal (x y : α) : (f x-f y)^2≤E x y+E y x := by
    have h0 := root_sum_squared_difference_le (a x y) (a y x) (hA x y) (hA y x)
    rw [hMarg,hMarg] at h0
    apply h0.trans
    have hL := sum_le_sum (s:=(univ : Finset β)) (fun z _=>hLoc x y z)
    simp only [add_mul,sum_add_distrib] at hL
    change _≤(∑ z,a x y z*err x y z)+(∑ z,a y x z*err y x z)
    simpa only [hSym x y] using hL
  have hSwap : (∑ x,∑ y,W x y*E y x)=B := by
    unfold B
    rw [sum_comm]
    exact sum_congr rfl (fun x _=>sum_congr rfl (fun y _=>by rw [show W y x=W x y from hRev y x]))
  have hEnergy : (∑ x,∑ y,W x y*(f x-f y)^2)≤2*B := by
    calc
      _ ≤ ∑ x,∑ y,W x y*(E x y+E y x) :=
        sum_le_sum (fun x _=>sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hLocal x y)
          (mul_nonneg (q.nonneg x) (hK x y))))
      _ = _ := by simp only [mul_add,sum_add_distrib,hSwap]; change B+B=2*B; ring
  have hV := (hPoincare f).trans (mul_le_mul_of_nonneg_left hEnergy (by positivity : 0≤M/2))
  have hH := hsq_le_two_variance_root_likelihood p q hq
  have hB : hsq p q≤2*M*B := by
    change hsq p q≤2*finiteVariance q f at hH
    nlinarith only [hH,hV]
  intro S
  exact (eventTVBound_hsq p q S).trans (Real.sqrt_le_sqrt hB)

end
end JSP960.CriticalQuery.Predictable
