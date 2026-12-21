module

public import CriticalQueryReferenceLateEmptyBill
public import CriticalQueryReferenceVetoFibers
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {Ω Z : Type*} [Fintype Ω] [DecidableEq Z]

theorem reference_weighted_fiber_mgf (p : FiniteLaw Ω) (H : Ω→Z)
    (a w : Ω→ℝ) (c : ℝ) (hw : ∀ x,0≤w x)
    (hW : ∀ x y,H x=H y→w x=w y)
    (hA : ∀ z,(∑ x∈univ.filter (fun x => H x=z),p.mass x*a x) ≤
      c*∑ x∈univ.filter (fun x => H x=z),p.mass x) :
    pathMean p (fun x => a x*w x) ≤ c*pathMean p w := by
  classical
  let S := (univ : Finset Ω).image H
  have hm : ∀ x∈(univ : Finset Ω),H x∈S := fun x hx => mem_image_of_mem H hx
  unfold pathMean
  rw [←Finset.sum_fiberwise_of_maps_to hm,←Finset.sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨y,_,hy⟩ := mem_image.mp hz
  have hW' (x : Ω) (hx : x∈univ.filter (fun x => H x=z)) : w x=w y :=
    hW x y (((mem_filter.mp hx).2).trans hy.symm)
  have hRe : (∑ x∈univ.filter (fun x => H x=z),p.mass x*(a x*w x))=
      (∑ x∈univ.filter (fun x => H x=z),p.mass x*a x)*w y := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [hW' x hx,mul_assoc]
  have hRe' : (∑ x∈univ.filter (fun x => H x=z),p.mass x*w x)=
      (∑ x∈univ.filter (fun x => H x=z),p.mass x)*w y := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [hW' x hx]
  rw [hRe,hRe',←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA z) (hw y)

/-- Iterate conditional row MGFs on one fixed graph law with a refining
observable tape. No frozen conditional independence of whole paths and
no separate disintegration into a finite ambient tape type is required. -/
theorem reference_refining_interval_mgf (p : FiniteLaw Ω) (H : ℕ→Ω→Z)
    (d : ℕ→Ω→ℝ) (j k : ℕ) (hjk : j≤k) (θ C : ℝ)
    (hRef : ∀ a b,a≤b→∀ x y,H b x=H b y→H a x=H a y)
    (hObs : ∀ i x y,H (i+1) x=H (i+1) y→d i x=d i y)
    (hOne : ∀ i<k,∀ z,
      (∑ x∈univ.filter (fun x => H i x=z),p.mass x*Real.exp (θ*d i x)) ≤
        Real.exp C*∑ x∈univ.filter (fun x => H i x=z),p.mass x) :
    pathMean p (fun x => Real.exp (θ*∑ i∈Ico j k,d i x)) ≤ Real.exp (C*((k-j:ℕ):ℝ)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [pathMean,p.total]
  | succ k hk ih =>
    have IH := ih (fun i hi z => hOne i (by omega) z)
    let W (x : Ω) := Real.exp (θ*∑ i∈Ico j k,d i x)
    have hw : ∀ x,0≤W x := fun _ => Real.exp_nonneg _
    have hW (x y : Ω) (hxy : H k x=H k y) : W x=W y := by
      unfold W
      congr 2
      apply sum_congr rfl
      intro i hi
      exact hObs i x y (hRef (i+1) k (by have := (mem_Ico.mp hi).2; omega) x y hxy)
    have Hstep := reference_weighted_fiber_mgf p (H k) (fun x => Real.exp (θ*d k x)) W
      (Real.exp C) hw hW (hOne k (by omega))
    calc
      _ = pathMean p (fun x => Real.exp (θ*d k x)*W x) := by
        congr 1
        funext x
        rw [sum_Ico_succ_top hk]
        unfold W
        rw [mul_add,Real.exp_add,mul_comm]
      _ ≤ Real.exp C*pathMean p W := Hstep
      _ ≤ Real.exp C*Real.exp (C*((k-j:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left IH (Real.exp_nonneg _)
      _ = _ := by
        rw [←Real.exp_add,show k+1-j=(k-j)+1 by omega,Nat.cast_add,Nat.cast_one]
        congr 1
        ring

end
end JSP960.CriticalQuery.Reference
