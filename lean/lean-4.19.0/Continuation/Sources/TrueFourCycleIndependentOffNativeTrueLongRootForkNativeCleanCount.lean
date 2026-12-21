module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRepeatNativePair
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_native_clean_count_from_link
    {I : Type*} [Fintype I] [DecidableEq I] (A : I→I→Prop)
    (P : Matrix I I ℝ) (h d C e : ℝ)
    (hh : 0<h) (hd : 0<d) (hC : 0≤C)
    (hP : ∀ x y,P x y=if A x y then h⁻¹ else 0)
    (j K : ℕ) (s : I) (hLong : 2*K≤j+1)
    (hNonneg : ∀ k x y,0≤(P^k) x y)
    (hEntry : ∀ k,0<k→k≤j+1→∀ x y,(P^k) x y≤C/h)
    (hMixed : ∀ k,K≤k→k≤j+1→∀ x y,(P^k) x y≤C/d)
    (hRel : |d*(P^(j+1)) s s-1|≤e) :
    |((univ.filter (fun w : Fin j→I=>Function.Injective (Fin.cons s w) ∧
       offLongRootEndpointLive A j s s w)).card:ℝ)/h^j - h/d| ≤
      h/d*(e+((j+1:ℕ):ℝ)^2*C^2/h) := by
  apply off_long_root_endpoint_clean_relative A P h d (C^2) e hh hd (sq_nonneg _) hP j s hRel
  intro b c hbc
  exact off_long_root_native_repeat_pair_bound P s j K b c hbc h d C hh hd hC hLong hNonneg hEntry hMixed

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
