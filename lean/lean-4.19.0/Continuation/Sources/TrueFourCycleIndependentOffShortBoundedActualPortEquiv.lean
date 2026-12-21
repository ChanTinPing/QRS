module

public import TrueFourCycleIndependentOffShortPortMultiplicity
public import TrueFourCycleIndependentOffShortRerootLiteralExposures
public import TrueFourCycleIndependentOffShortInjectiveTailFromWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- This test uses the full original positive cutoff. In the port
coordinates its upper trunk limit depends on both local lengths. -/
def OffShortInjectiveNativeWindow (B L J k : ℕ)
    (W V : DegreeGateWord) : Prop :=
  B≤k ∧ W.length≤k+1+L ∧ V.length≤k+1+L ∧
    W.length+V.length≤J+(k+1)

def OffShortInjectivePortWindow (B L J k : ℕ)
    (p : OffShortLocalPort) : Prop :=
  B≤k ∧ p.2.2.2.1.length≤L ∧ p.2.2.2.2.length≤L ∧
    k+1+p.2.2.2.1.length+p.2.2.2.2.length≤J

theorem off_short_exact_port_window (B L J k : ℕ)
    (p : OffShortLocalPort) (P : DegreeGateWord) (hk : P.length=k) :
    let D := offShortPortGraft p P
    OffShortInjectiveNativeWindow B L J k D.leftWord D.rightWord ↔
      OffShortInjectivePortWindow B L J k p := by
  rcases p with ⟨σ,j,j',U,V⟩
  dsimp only [offShortPortGraft,OffShortInjectiveNativeWindow,OffShortInjectivePortWindow,
    OffShortRawParts.leftWord,OffShortRawParts.rightWord]
  simp only [List.length_append,List.length_cons,List.length_nil,hk,Nat.zero_add]
  omega

/-- Single roster equivalence from the literal ordered admitted
words to a bounded port and admitted common trunk. `defect0` is
evaluated on the literal ordered native words, not a set image. -/
def offShortBoundedOriginalPortEquiv (T : Finset Offer) (e : Edge)
    (d k B L J : ℕ) (τ : Offer) (defect0 : DegreeGateWord→DegreeGateWord→Prop) :
    offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ defect0 W V) ≃
    {x : OffShortLocalPort × DegreeGateWord //
      let D := offShortPortGraft x.1 x.2
      x.2.length=k ∧ offShortLocalAdmitted T e d τ D ∧
        OffShortInjectivePortWindow B L J k x.1 ∧ defect0 D.leftWord D.rightWord} :=
  (offShortOriginalPortEquiv T e d k τ
    (fun W V=>OffShortInjectiveNativeWindow B L J k W V ∧ defect0 W V)).trans
    { toFun := fun x=>⟨x.val, x.property.1,x.property.2.1,
        (off_short_exact_port_window B L J k x.val.1 x.val.2 x.property.1).mp
          x.property.2.2.1,x.property.2.2.2⟩
      invFun := fun x=>⟨x.val, x.property.1,x.property.2.1,
        (off_short_exact_port_window B L J k x.val.1 x.val.2 x.property.1).mpr
          x.property.2.2.1,x.property.2.2.2⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
