module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeClosedChart
public import TrueFourCycleEffectiveShortOccupiedPathChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Use the very same positive closed-path roster already priced by
the fixed-length physical wheel bound. Ordered path orientation is
kept, so a factor two is not inserted here. -/
theorem effective_proxy_native_cone_closed_path_chart
    {k : ℕ} {T : Offer} {g : Graph} {first : Edge} {D : ℝ} (hD : D≠0)
    (u : GraphVertex g) (xs : Fin (k+3)↪ℕ)
    (h : (OwnedMarkedCore.cone u.val (k+2) xs).valid T g first) :
    ∃ y : effectivePhysicalClosedPath g k D,
      y.1=u ∧ ∀ i,offEndpoint y.1.val (y.2.1 i).1.1=xs i := by
  obtain ⟨y,hy,hSide,hClose⟩:=effective_proxy_native_cone_closed_walk u xs h
  have hRing (i : Fin (k+3)) : effectivePhysicalLink g u D (y i) (y (rimNext i))≠0 := by
    have hi := i.isLt
    by_cases H : i.val+1<k+3
    · let j : Fin (k+2) := ⟨i.val,by omega⟩
      have hji : j.castSucc=i := Fin.ext rfl
      have hjs : rimNext i=j.succ := by
        unfold rimNext
        rw [dite_eq_left H]
        rfl
      rw [hjs,←hji,hSide]
      exact inv_ne_zero hD
    · have hLast : i=Fin.last (k+2) := Fin.ext (by change i.val=k+2;omega)
      have hFirst : rimNext i=0 := by unfold rimNext;rw [dite_eq_right H];rfl
      rw [hFirst,hLast,hClose]
      exact inv_ne_zero hD
  exact ⟨⟨u,⟨y,hRing⟩⟩,rfl,hy⟩

/-- An ordered native closed-path chart also identifies the seed: the
centre and the first/last recovered labels determine the unique offer.
Thus summing over actual seeds introduces no hidden orientation
multiplicity at a fixed path length. -/
theorem effective_proxy_native_cone_seed_unique
    {k : ℕ} {T S : Offer} {g : Graph} {first next : Edge} {D : ℝ}
    (y : effectivePhysicalClosedPath g k D)
    (xs zs : Fin (k+3)↪ℕ)
    (hx : (OwnedMarkedCore.cone y.1.val (k+2) xs).valid T g first)
    (hz : (OwnedMarkedCore.cone y.1.val (k+2) zs).valid S g next)
    (hx' : ∀ i,offEndpoint y.1.val (y.2.1 i).1.1=xs i)
    (hz' : ∀ i,offEndpoint y.1.val (y.2.1 i).1.1=zs i) :
    T=S ∧ xs=zs := by
  have E : xs=zs := by
    apply Function.Embedding.ext
    intro j
    exact (hx' j).symm.trans (hz' j)
  refine ⟨offer_eq_of_verts_eq ?_,E⟩
  rw [hx.2.2.1,hz.2.2.1,E]

#print axioms effective_proxy_native_cone_closed_path_chart
#print axioms effective_proxy_native_cone_seed_unique
end
end JSP960.TrueFourCycle
