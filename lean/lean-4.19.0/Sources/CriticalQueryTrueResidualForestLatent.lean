module

public import CriticalQueryTrueResidualForestSwitch
public import CriticalQueryHellingerProjection
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def exteriorRootMass (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (x y : α) (z : β) : ℝ :=
  (∑ ω,if F ω=x∧X x y ω=z then P.mass ω else 0)/q.mass x

omit [Fintype β] in
theorem exteriorRootMass_nonneg (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (x y : α) (z : β) :
    0≤exteriorRootMass P F X q x y z := by
  unfold exteriorRootMass
  exact div_nonneg (sum_nonneg fun ω _=>by split <;> [apply P.nonneg; exact le_rfl]) (q.nonneg x)

theorem exteriorRootMass_sum (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β)
    (q : FiniteLaw α) (x y : α) :
    ∑ z,exteriorRootMass P F X q x y z=(mapLaw P F).mass x/q.mass x := by
  classical
  unfold exteriorRootMass
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro ω _
  by_cases h : F ω=x
  · simp only [h,true_and,mapLaw,pushMass]
    rw [sum_eq_single (X x y ω)]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  · simp [h,mapLaw,pushMass]

theorem latent_exterior_switch_energy
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β) (q : FiniteLaw α)
    (hq : ∀ x,0<q.mass x) (K : α→α→ℝ) (err : α→α→β→ℝ) :
    (∑ x,∑ y,q.mass x*K x y*(∑ z,exteriorRootMass P F X q x y z*err x y z)) =
      mean P (fun ω => ∑ y,K (F ω) y*err (F ω) y (X (F ω) y ω)) := by
  classical
  let W x y z := ∑ ω,if F ω=x∧X x y ω=z then P.mass ω else 0
  have hTerm (x y : α) :
      q.mass x*K x y*(∑ z,exteriorRootMass P F X q x y z*err x y z)=
      ∑ ω,if F ω=x then P.mass ω*K x y*err x y (X x y ω) else 0 := by
    simp only [mul_sum]
    unfold exteriorRootMass
    have hCancel (z : β) : q.mass x*K x y*((W x y z/q.mass x)*err x y z)=
        W x y z*(K x y*err x y z) := by field_simp [(hq x).ne']; ring
    change (∑ z,q.mass x*K x y*((W x y z/q.mass x)*err x y z))=_
    simp_rw [hCancel,W,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    by_cases H : F ω=x
    · simp only [H,true_and]
      rw [sum_eq_single (X x y ω)]
      · simp; ring
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · simp [H]
  simp_rw [hTerm]
  conv_lhs =>
    arg 2
    intro x
    rw [sum_comm]
  rw [sum_comm]
  unfold mean
  apply sum_congr rfl
  intro ω _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (F ω)]
  · simp; ring
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Lift each proposed pair of local forests to its own common exterior
label set. The final energy averages all pairwise exterior projections
against the single true original assignment law. -/
theorem forest_latent_exterior_eventTV
    (P : FiniteLaw Ω) (F : Ω→α) (X : α→α→Ω→β) (q : FiniteLaw α)
    (hq : ∀ x,0<q.mass x) (K : α→α→ℝ) (M : ℝ)
    (hK : ∀ x y,0≤K x y) (hM : 0≤M)
    (hRev : ∀ x y,q.mass x*K x y=q.mass y*K y x)
    (hPoincare : ∀ f : α→ℝ, finiteVariance q f≤(M/2)*∑ x,∑ y,q.mass x*K x y*(f x-f y)^2)
    (err : α→α→β→ℝ)
    (hSym : ∀ x y z,err x y z=err y x z)
    (hLoc : ∀ x y z,
      (√(exteriorRootMass P F X q x y z)-√(exteriorRootMass P F X q y x z))^2≤
        (exteriorRootMass P F X q x y z+exteriorRootMass P F X q y x z)*err x y z) :
    EventTVBound (mapLaw P F).mass q.mass
      (√(2*M*(mean P (fun ω => ∑ y,K (F ω) y*err (F ω) y (X (F ω) y ω))))) := by
  rw [←latent_exterior_switch_energy P F X q hq K err]
  exact forest_eventTV_of_shared_switch (mapLaw P F) q hq K M hK hM hRev hPoincare
    (exteriorRootMass P F X q) err (exteriorRootMass_nonneg P F X q)
    (exteriorRootMass_sum P F X q) hSym hLoc

end
end JSP960.CriticalQuery.Predictable
