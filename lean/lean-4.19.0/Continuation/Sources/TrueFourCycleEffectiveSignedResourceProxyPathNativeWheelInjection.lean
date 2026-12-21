module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeWheelRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Literal ordered native closed cones inject into the physical fixed
length wheel roster. If the input includes a redundant choice of a
distinguished role, use a separate finite role sum first. -/
theorem effective_proxy_native_cone_wheel_injection {X : Type*}
    {g : Graph} {k : ℕ} {D : ℝ} (hD : D≠0)
    (T : X→Offer) (ctr : X→GraphVertex g) (xs : X→(Fin (k+3)↪ℕ))
    (first : X→Edge)
    (h : ∀ x,(OwnedMarkedCore.cone (ctr x).val (k+2) (xs x)).valid (T x) g (first x))
    (hInj : Function.Injective (fun x=>(T x,ctr x,xs x))) :
    Nonempty (X ↪ effectivePhysicalClosedPath g k D) := by
  classical
  choose y hc hx using fun x=>effective_proxy_native_cone_closed_path_chart hD (ctr x) (xs x) (h x)
  refine ⟨⟨y,?_⟩⟩
  intro a b hab
  have hc' : ctr a=ctr b := (hc a).symm.trans ((congrArg Sigma.fst hab).trans (hc b))
  have hX : xs a=xs b := by
    apply Function.Embedding.ext
    intro j
    have E := congrArg (fun y : effectivePhysicalClosedPath g k D=>
      offEndpoint y.1.val (y.2.1 j).1.1) hab
    exact (hx a j).symm.trans (E.trans (hx b j))
  have hT : T a=T b := by
    apply offer_eq_of_verts_eq
    calc
      faceVerts (T a) = {(ctr a).val,xs a 0,xs a (Fin.last (k+2))} := (h a).2.2.1
      _ = {(ctr b).val,xs b 0,xs b (Fin.last (k+2))} := by rw [hc',hX]
      _ = _ := (h b).2.2.1.symm
  exact hInj (by simp only [hT,hc',hX])

#print axioms effective_proxy_native_cone_wheel_injection
end
end JSP960.TrueFourCycle
