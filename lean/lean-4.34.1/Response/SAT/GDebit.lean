module

public import Response.SAT.GInvoice
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Reflection
open ER (Law)
variable {ρ : Law} {ν A : ChannelLaw}

def debit (ρ : Law) (o : Bool) (x : Batch) :=
  ∫ Z, (∫ Y, billAt x.1.1 x.1.2 (o,x.2) Z Y ∂ρ.toMeasure) ∂ρ.toMeasure

theorem debit_law {σ : Law} (ha : Calibrated σ A) (hs : safe σ)
    (hr : Regular ρ) (hn : Calibrated ρ ν) (o : Bool) :
    Integrable (debit ρ o) (gather ν A) ∧
    (∫ z, debit ρ o z ∂gather ν A) = charge o A (hit (End.full ρ) ν) := by
  obtain ⟨hi,he⟩ := invoice_law ha hs hr hn o
  unfold siblings at hi he
  rw [integral_prod _ hi] at he
  have hh : (fun x => ∫ y, invoice o (x,y) ∂ρ.toMeasure.prod ρ.toMeasure)
      =ᵐ[gather ν A] debit ρ o := by
    filter_upwards [hi.prod_right_ae] with x hx
    exact integral_prod _ hx
  exact ⟨hi.integral_prod_left.congr hh,(integral_congr_ae hh).symm.trans he⟩

theorem pay_law {σ : Law} (ha : Calibrated σ A) (hs : safe σ)
    (hr : Regular ρ) (hn : Calibrated ρ ν) :
    Integrable (Function.uncurry (pay ρ A)) ((cloud ν).prod (cloud ν)) ∧
    (∫ z, pay ρ A z.1 z.2 ∂(cloud ν).prod (cloud ν)) =
      charge true A (hit (End.full ρ) ν) + charge false A (hit (End.full ρ) ν) := by
  let f (o : Bool) (p : Node × Node) := ∫ s, debit ρ o (p,s) ∂coupled A A
  have hi (o : Bool) : Integrable (f o) ((cloud ν).prod (cloud ν)) :=
    (debit_law ha hs hr hn o).1.integral_prod_left
  have he (o : Bool) : (∫ z, f o z ∂(cloud ν).prod (cloud ν)) =
      charge o A (hit (End.full ρ) ν) :=
    (integral_prod _ (debit_law ha hs hr hn o).1).symm.trans
      (debit_law ha hs hr hn o).2
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hi i),?_⟩
  change (∫ z, ∑ i, f i z ∂(cloud ν).prod (cloud ν)) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [he,Fintype.sum_bool]
end Response.SAT.Frame
#print axioms Response.SAT.Frame.pay_law