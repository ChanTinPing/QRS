module

public import SATDotMomentGridLedger
@[expose] public section

/-! The numerical checker computes a natural dot product on a list.
This connector reads it as the same finite real probe sum. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Finset

theorem natural_list_dot_as_finite {n : ℕ} {a b : List ℕ}
    (ha : a.length=n) (hb : b.length=n) :
    (List.zipWith Nat.mul a b).sum =
      ∑ i : Fin n, a[i.val]?.getD 0*b[i.val]?.getD 0 := by
  let z : Fin n → ℕ := fun i => a[i.val]?.getD 0*b[i.val]?.getD 0
  have hz : List.zipWith Nat.mul a b = List.ofFn z := by
    apply List.ext_getElem
    · simp [ha,hb]
    · intro i hi hj
      have hai : i<a.length := by simpa [ha] using (show i<n by simpa using hj)
      have hbi : i<b.length := by simpa [hb] using (show i<n by simpa using hj)
      rw [List.getElem_zipWith,List.getElem_ofFn]
      simp [z,hai,hbi]
  simp only [hz,List.sum_ofFn,z]

theorem scaled_list_dot {n : ℕ} {a b : List ℕ} (ha : a.length=n) (hb : b.length=n) :
    (((List.zipWith Nat.mul a b).sum:ℕ):ℝ)/10^18 =
      ∑ i : Fin n, ((a[i.val]?.getD 0:ℝ)/10^9)*((b[i.val]?.getD 0:ℝ)/10^9) := by
  rw [natural_list_dot_as_finite ha hb,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp only [Nat.cast_mul]
  ring

theorem all_zip_of_fin {A B : Type} [Inhabited A] [Inhabited B] {n : ℕ}
    {xs : List A} {ys : List B} {f : A → B → Bool}
    (hx : xs.length=n) (hy : ys.length=n)
    (h : (List.zipWith f xs ys).all id = true) (i : Fin n) :
    f (xs[i.val]?.getD default) (ys[i.val]?.getD default) = true := by
  have hxi : i.val<xs.length := by simp [hx,i.isLt]
  have hyi : i.val<ys.length := by simp [hy,i.isLt]
  have hi : i.val<(List.zipWith f xs ys).length := by simp [hx,hy,i.isLt]
  have he : (List.zipWith f xs ys)[i.val] ∈ List.zipWith f xs ys := List.getElem_mem hi
  have hh := (List.all_eq_true.mp h) _ he
  simpa [List.getElem_zipWith,hxi,hyi] using hh

#print axioms all_zip_of_fin
#print axioms scaled_list_dot
end Response.SATSign.DotMoment

