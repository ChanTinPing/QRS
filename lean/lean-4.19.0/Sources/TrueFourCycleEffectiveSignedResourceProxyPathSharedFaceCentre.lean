module

public import TrueFourCycleEffectiveSignedResourceProxyPathSharedCentre
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- One shared named face pays its clock only once. For the positive
local bound it is enough to retain its own rim survival; all remaining
centre factors may be bounded by one. -/
theorem effective_proxy_shared_face_center_upper
    {x D p R H : ℝ} (hD : 0<D) (hR : 0≤R)
    (hR' : R≤p*Real.exp (-x)) (hH : 0≤H ∧ H≤1) :
    |(Real.exp (2*x)/D)*R*H|≤(p/D)*Real.exp x := by
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hR) hH.1)]
  calc
    _ ≤ (Real.exp (2*x)/D)*R :=
      mul_le_of_le_one_right (by positivity) hH.2
    _ ≤ (Real.exp (2*x)/D)*(p*Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left hR' (by positivity)
    _ = _ := by
      have h : Real.exp (2*x)*Real.exp (-x)=Real.exp x := by
        rw [←Real.exp_add,show 2*x+ -x=x by ring]
      calc
        _ = p/D*(Real.exp (2*x)*Real.exp (-x)) := by ring
        _ = _ := by rw [h]

#print axioms effective_proxy_shared_face_center_upper
end
end JSP960.TrueFourCycle

