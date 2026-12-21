module

public import SATDotMomentCoverage
@[expose] public section

/-! Minimal list append connector for exact finite chart shards.  Avoids
importing the separate 59-probe high-moment tail solely for this lemma. -/
namespace Response.SATSign.DotMoment.NumericAxis

theorem intervalChain_append {J : Type} {ends : J → ℤ×ℤ}
    {lo mid hi : ℤ} {xs ys : List J}
    (hx : intervalChain ends mid lo xs=true)
    (hy : intervalChain ends hi mid ys=true) :
    intervalChain ends hi lo (xs++ys)=true := by
  induction xs generalizing lo with
  | nil =>
    have h : lo=mid := of_decide_eq_true hx
    simpa only [List.nil_append,h] using hy
  | cons x xs ih =>
    have h' := Bool.and_eq_true_iff.mp hx
    exact Bool.and_eq_true_iff.mpr ⟨h'.1,ih h'.2⟩

#print axioms intervalChain_append
end Response.SATSign.DotMoment.NumericAxis
