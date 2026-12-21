module

public import Response.SATSign.FaceNegativeKernel
@[expose] public section

namespace Response.SATSign

/-- Same-side error after removing two disjoint blocks. A single rational
square pays the mixed term; no optimizer or floating tolerance is used. -/
theorem signedTail_mixed_price {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)*((8634/10^6:ℝ)*a+(39045/10^6:ℝ)*b) ≤
      (22/1000:ℝ)*a^2+(9/100:ℝ)*b^2 := by
  nlinarith only [sq_nonneg (a-2*b),sq_nonneg a,sq_nonneg b,mul_nonneg ha hb]

/-- The source comparison charges the response error and the omitted
read, on separate sides of the same existing square budget. -/
theorem signedTail_positive_cross {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    2*a*Real.sqrt b ≤ (95/1000:ℝ)*a^2+b/(95/1000:ℝ) := by
  have h := sq_nonneg ((95/1000:ℝ)*a-Real.sqrt b)
  have hs := Real.sq_sqrt hb
  nlinarith only [h,hs]

theorem signedTail_constant_budget {a b : ℝ}
    (ha : a≤198/10^8) (hb : b≤355/10^8) :
    a+b+2*(152/10^7:ℝ)^2/(2/10^4:ℝ) ≤81/10^7 := by
  norm_num at *
  linarith only [ha,hb]

theorem signedTail_combined_budget {s t a b : ℝ}
    (hs : 0≤s) (ht : 0≤t) (ha0 : 0≤a)
    (ha : a/(95/1000:ℝ)≤198/10^8) (hb : b≤355/10^8) :
    (s+t)*((8634/10^6:ℝ)*s+(39045/10^6:ℝ)*t)+2*s*Real.sqrt a+
      b+2*(152/10^7:ℝ)^2/(2/10^4:ℝ) ≤
      (117/1000:ℝ)*s^2+(9/100:ℝ)*t^2+81/10^7 := by
  linarith only [signedTail_mixed_price hs ht,signedTail_positive_cross hs ha0,signedTail_constant_budget ha hb]

end Response.SATSign
