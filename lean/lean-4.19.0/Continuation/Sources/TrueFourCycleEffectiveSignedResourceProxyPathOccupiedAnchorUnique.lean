module

public import TrueFourCycleEffectiveSignedResourceProxyPathOrientedIncidenceBranches
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- The actual common endpoint is identified by the two different
sorted physical resources, not by a separate choice for each path.
This is the anchor uniqueness needed to collect signed cores. -/
theorem effective_proxy_common_endpoint_unique {e f : Edge} {x y : ℕ}
    (he : e.1<e.2) (hf : f.1<f.2) (hne : e≠f)
    (hex : endpointOf e x) (hey : endpointOf e y)
    (hfx : endpointOf f x) (hfy : endpointOf f y) : x=y := by
  by_contra hxy
  apply hne
  rcases hex with hex|hex <;> rcases hey with hey|hey <;>
    rcases hfx with hfx|hfx <;> rcases hfy with hfy|hfy <;>
    exact Prod.ext (by omega) (by omega)

theorem effective_proxy_oriented_star_pair_key_unique
    (g : Graph) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (x y : EffectiveProxyOrientedStarPair g)
    (hNe : x.2.1.val.val≠x.2.2.val.val)
    (h1 : x.2.1.val=y.2.1.val) (h2 : x.2.2.val=y.2.2.val) : x=y := by
  rcases x with ⟨u,a,b⟩
  rcases y with ⟨v,c,d⟩
  change a.val=c.val at h1
  change b.val=d.val at h2
  change a.val.val≠b.val.val at hNe
  have hC : endpointOf a.val.val v.val := by rw [h1];exact c.property
  have hD : endpointOf b.val.val v.val := by rw [h2];exact d.property
  have hu : u=v := Subtype.ext (effective_proxy_common_endpoint_unique
    (hSort _ a.val.property) (hSort _ b.val.property) hNe
    a.property hC b.property hD)
  subst v
  have ha : a=c := Subtype.ext h1
  have hb : b=d := Subtype.ext h2
  subst c
  subst d
  rfl

#print axioms effective_proxy_oriented_star_pair_key_unique
end
end JSP960.TrueFourCycle
