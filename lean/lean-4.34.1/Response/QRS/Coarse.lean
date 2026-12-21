module

public import Response.QRS.Post
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS
variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : ι → Type} {B : Type}
  {F G : ι → Type} [∀ i, Fintype (F i)]
  {T : Input A → B → ℝ≥0}

theorem MergeLaw.coarse [Fintype B] (h : MergeLaw T) (p : Record F A)
    (g : ∀ i, F i → G i → ℝ≥0) (b : ∀ i, G i)
    (hq : massTotal (respond T (reduce p g) b) ≠ 0) :
    let w := fun a => route g a b
    let y := respond T p
    let q := respond T (reduce p g) b
    (∑ a, weights w y q a) = 1 ∧
    ∀ k, (∑ a, weights w y q a * normalizeMass (y a) k) = normalizeMass q k :=
  calibrated (h.transport p g b) hq

theorem MergeLaw.calibration [Fintype B] (h : MergeLaw T) (p : Record F A)
    (hq : massTotal (T (collapse p)) ≠ 0) :
    let y := respond T p
    let q := T (collapse p)
    (∑ a, massTotal (y a)/massTotal q) = 1 ∧
    ∀ k, (∑ a, massTotal (y a)/massTotal q * normalizeMass (y a) k) = normalizeMass q k := by
  have he : T (collapse p) = ∑ a, (1:ℝ≥0) • respond T p a := by simp [h.forget p]
  simpa only [weights,one_mul] using calibrated he hq

/-- All future responses commute precisely when the joint answer masses do.
It suffices to test a single output letter, with arbitrary acceptance. -/
theorem universal [∀ i, Fintype (A i)] (p : Record F A) (q : Record G A)
    (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i) :
    (∀ T : Input A → Unit → ℝ≥0, MergeLaw T →
      respond T q b = ∑ x, w x • respond T p x) ↔
    (∀ a, joint q b a = ∑ x, w x * joint p x a) := by
  classical
  refine ⟨?_,fun h _ hT => hT.joint_transport p q w b h⟩
  intro h a
  let K : Table A Unit := fun t _ => if t = a then 1 else 0
  have he := congrFun (h (evalTable K) (table_merge K)) ()
  simpa [respond,evalTable,K,joint,Finset.sum_apply] using he

end Response.QRS
#print axioms Response.QRS.universal
#print axioms Response.QRS.MergeLaw.coarse
#print axioms Response.QRS.MergeLaw.calibration
