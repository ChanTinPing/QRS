module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawPhysicalTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateThird (e : Edge) (t : Offer) : ℕ :=
  if e = (t.a,t.b) then t.c else if e = (t.b,t.c) then t.a else t.b

theorem degree_gate_third_desc (e : Edge) (t : Offer) (he : e∈t.edges) :
    degreeGateThird e t ≠ e.1 ∧ degreeGateThird e t ≠ e.2 ∧
    t.edges.toFinset.erase e =
      {canonicalEdge e.1 (degreeGateThird e t),canonicalEdge e.2 (degreeGateThird e t)} := by
  have hab := t.ab
  have hbc := t.bc
  have hac := hab.trans hbc
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  all_goals
    simp [degreeGateThird, canonicalEdge, Offer.edges, List.toFinset_cons,
      Nat.ne_of_lt hab,Nat.ne_of_lt hbc,Nat.ne_of_lt hac,
      Nat.ne_of_gt hab,Nat.ne_of_gt hbc,Nat.ne_of_gt hac,
      min_eq_left hab.le,min_eq_left hbc.le,min_eq_left hac.le,
      min_eq_right hab.le,min_eq_right hbc.le,min_eq_right hac.le,
      max_eq_left hab.le,max_eq_left hbc.le,max_eq_left hac.le,
      max_eq_right hab.le,max_eq_right hbc.le,max_eq_right hac.le,
      Finset.erase_insert, Finset.erase_insert_of_ne, Finset.pair_comm] 

theorem degree_gate_offer_third_injective (e : Edge) (t u : Offer)
    (ht : e∈t.edges) (hu : e∈u.edges) (h : degreeGateThird e t=degreeGateThird e u) : t=u := by
  obtain ⟨ht₁,_,htE⟩ := degree_gate_third_desc e t ht
  obtain ⟨_,_,huE⟩ := degree_gate_third_desc e u hu
  have hNe : canonicalEdge e.1 (degreeGateThird e t) ≠ e := by
    have hnd : degreeGateThird e t ≠ e.2 := (degree_gate_third_desc e t ht).2.1
    by_cases hz : e.1 ≤ degreeGateThird e t
    · intro heq
      exact hnd (by simpa [canonicalEdge,min_eq_left hz,max_eq_right hz] using congrArg Prod.snd heq)
    · intro heq
      have hz' := le_of_not_ge hz
      exact ht₁ (by simpa [canonicalEdge,min_eq_right hz',max_eq_left hz'] using congrArg Prod.fst heq)
  have htM : canonicalEdge e.1 (degreeGateThird e t)∈t.edges := by
    apply List.mem_toFinset.mp
    apply mem_of_mem_erase (a:=e)
    rw [htE]
    simp
  have huM : canonicalEdge e.1 (degreeGateThird e t)∈u.edges := by
    apply List.mem_toFinset.mp
    apply mem_of_mem_erase (a:=e)
    rw [huE,h]
    simp
  exact offer_eq_of_two_edges (Ne.symm hNe) ht htM hu huM

def degreeGatePhysicalWordLabel (e : Edge) (z : Offer × Edge) : ℕ × Bool :=
  (degreeGateThird e z.1, decide (z.2 = canonicalEdge e.1 (degreeGateThird e z.1)))

theorem degree_gate_physical_word_label_step_injective (e : Edge) (z w : Offer × Edge)
    (hz : e ∈ z.1.edges) (hw : e ∈ w.1.edges)
    (hz' : z.2 ∈ degreeGateFirstChildren e z.1) (hw' : w.2 ∈ degreeGateFirstChildren e w.1)
    (h : degreeGatePhysicalWordLabel e z = degreeGatePhysicalWordLabel e w) : z=w := by
  obtain ⟨t,x⟩ := z
  obtain ⟨s,y⟩ := w
  change e∈t.edges at hz
  change e∈s.edges at hw
  have ht : t=s := degree_gate_offer_third_injective e t s hz hw (congrArg Prod.fst h)
  subst s
  have hs := congrArg Prod.snd h
  change decide (x=canonicalEdge e.1 (degreeGateThird e t)) =
    decide (y=canonicalEdge e.1 (degreeGateThird e t)) at hs
  change x∈t.edges.toFinset.erase e at hz'
  change y∈t.edges.toFinset.erase e at hw'
  rw [(degree_gate_third_desc e t hz).2.2] at hz' hw'
  simp only [mem_insert,mem_singleton] at hz' hw'
  rcases hz' with hx|hx <;> rcases hw' with hy|hy
  all_goals first | rw [hx,hy] at hs ⊢; simp_all | exact congrArg (Prod.mk t) (hx.trans hy.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
