module

public import TrueFourCycleFreshShortNativeStandardWheel
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped Classical
noncomputable section

abbrev OffFreshShortAttachedCode (N r : ℕ) := OffFreshShortWheelCode N r × Fin N

def offFreshShortAttachedLabels {N r : ℕ} (x : OffFreshShortAttachedCode N r) :
    Fin N × (Fin ((r+3)+1)→Fin N) :=
  (x.1.1, Fin.lastCases x.2 x.1.2.rim)

theorem off_fresh_short_attached_labels_inj {N r : ℕ} :
    Function.Injective (offFreshShortAttachedLabels (N:=N) (r:=r)) := by
  intro x y h
  have h₁ : x.1.1=y.1.1 := congrArg Prod.fst h
  have hFun := congrArg Prod.snd h
  have h₂ : x.2=y.2 := by
    have H := congrFun hFun (Fin.last (r+3))
    simpa only [offFreshShortAttachedLabels,Fin.lastCases_last] using H
  have h₃ : offFreshShortWheelLabels x.1=offFreshShortWheelLabels y.1 := by
    apply Prod.ext h₁
    funext i
    have H := congrFun hFun i.castSucc
    simpa only [offFreshShortAttachedLabels,offFreshShortWheelLabels,
      Fin.lastCases_castSucc] using H
  exact Prod.ext (off_fresh_short_wheel_labels_inj h₃) h₂

end
end JSP960.TrueFourCycle
