module

public import TrueFourCycleNativeLateLongEffectiveCanonical
public import TrueFourCycleNativeLateLongNamedCanonicalCfg
@[expose] public section

/-! Both effective exterior sectors at the same true integer cut,
under their actual accepted-prefix law. The named and ordinary
pivots are fully paid, including the raw complement; no signed
cancellation or final source identification is assumed here. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (ValidAnchoredInitialLink N L v a b) := Fintype.ofFinite _

set_option maxHeartbeats 10000000 in
theorem eventually_canonical_native_long_full_exterior (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c A : ℕ),A≤2*nativeTerminalDepth n+1 →
      ∀ tt : (k : Fin A)→ValidAnchoredInitialLink n (k.val+1) v a c→Fin 3→ℝ,
      (∑ k : Fin A,if 3≤k.val+1 then
        ∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
          (actualNativeLongEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongOrdinaryCfg n T (k.val+1) v y.val.val (tt k y))+
          actualNativeLongNamedEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongNamedCfg n T (k.val+1) v y.val.val (tt k y)))
        else 0)≤2*((n:ℝ)^(-9/4:ℝ)+(n:ℝ)^(-W)) := by
  classical
  filter_upwards [eventually_native_long_exterior_full_stopped_ordinary_sum W,
    eventually_native_long_exterior_full_stopped_named_sum W] with n hOrd hNamed
  intro T v a c A hA tt
  have ho := hOrd T v a c A hA (fun k y=>canonicalNativeLongOrdinaryCfg n T (k.val+1) v y.val.val (tt k y))
  have hn := hNamed T v a c A hA (fun k y=>canonicalNativeLongNamedCfg n T (k.val+1) v y.val.val (tt k y))
  have hSplit : ∀ (k : Fin A), (if 3≤k.val+1 then
        ∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
          (actualNativeLongEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongOrdinaryCfg n T (k.val+1) v y.val.val (tt k y))+
          actualNativeLongNamedEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongNamedCfg n T (k.val+1) v y.val.val (tt k y))) else 0) =
      (if 3≤k.val+1 then ∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
          actualNativeLongEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongOrdinaryCfg n T (k.val+1) v y.val.val (tt k y)) else 0)+
      (if 3≤k.val+1 then ∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
          actualNativeLongNamedEffectivePrefixMass n T (k.val+1) v y.val.val
            (canonicalNativeLongNamedCfg n T (k.val+1) v y.val.val (tt k y)) else 0) := by
    intro k
    split <;> simp_all only [if_pos,if_neg,zero_add,Finset.sum_add_distrib]
  have h := Finset.sum_congr rfl (fun k (_ : k∈(Finset.univ : Finset (Fin A)))=>hSplit k)
  rw [h,Finset.sum_add_distrib,two_mul]
  exact add_le_add ho hn

end
end JSP960.TrueFourCycle
