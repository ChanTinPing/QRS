module

public import TrueFourCycleIndependentOffFreshReverseArmAfterTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- For a fixed common entrance focus, disjoint outward internal
labels rule out duplicate first candidates, unless both arms are
the short one-step arms ending immediately at the meeting point. -/
theorem off_fresh_long_same_port_heads_differ
    (A B : List ℕ) (v x y : ℕ)
    (hA : (A++[v]).head?=some x) (hB : (B++[v]).head?=some y)
    (hDis : A.Disjoint B) (hvA : v∉A) (hvB : v∉B)
    (hLong : 0<A.length+B.length) :
    x≠y := by
  intro h
  subst y
  cases A with
  | nil =>
    have hx : v=x := Option.some.inj hA
    cases B with
    | nil => simp at hLong
    | cons z B =>
      have hz : z=x := Option.some.inj hB
      apply hvB
      exact List.mem_cons.mpr (Or.inl (hx.trans hz.symm))
  | cons z A =>
    have hz : z=x := Option.some.inj hA
    cases B with
    | nil =>
      have hx : v=x := Option.some.inj hB
      apply hvA
      exact List.mem_cons.mpr (Or.inl (hx.trans hz.symm))
    | cons w B =>
      have hw : w=x := Option.some.inj hB
      exact List.disjoint_left.mp hDis List.mem_cons_self
        (List.mem_cons.mpr (Or.inl (hz.trans hw.symm)))

/-- The parent triangle at a chosen link entrance is not the
first selected face if its remaining vertex is not the first
outward label. This is the precise inherited-parent check in both
long geometry cases. -/
theorem off_fresh_entrance_avoids_known_parent
    (G : Graph) (a x y : ℕ) (base parent : Offer)
    (hLink : offFreshPhysicalLink G a x y)
    (hThird : degreeGateThird (JSP960.RemovalTerminalLaw.canonicalEdge a x) parent≠y) (Y : List ℕ) :
    offFreshEntranceAllowed (offFreshTotalFace a base) x (some parent) (y::Y) := by
  intro he
  apply hThird
  have hp := Option.some.inj he
  rw [hp,off_fresh_total_face_of_link G a base x y hLink]
  exact (off_fresh_face_exact a x y hLink.2.1.symm hLink.2.2.1.symm hLink.1).2.1

#print axioms off_fresh_long_same_port_heads_differ
#print axioms off_fresh_entrance_avoids_known_parent
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
