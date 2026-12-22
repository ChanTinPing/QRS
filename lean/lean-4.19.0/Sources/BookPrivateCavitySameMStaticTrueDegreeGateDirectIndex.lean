module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

abbrev DegreeGateDirectIndex (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer) :=
  Σ t : {t // t∈degreeGateFirstOffers T e p}, Option
    (Σ r : {r // r∈degreeGateFirstChildren e t.1}, {q // q∈degreeGateDirectRoster T d r.1 (some t.1)})

def degreeGateDirectEncode (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (a : DegreeGateDirectIndex T d e p) :
    {q // q∈degreeGateDirectRoster T (d+1) e p} := by
  obtain ⟨t,x⟩ := a
  cases x with
  | none =>
    refine ⟨([],t.1),?_⟩
    exact mem_biUnion.mpr ⟨t.1,t.2,mem_insert_self _ _⟩
  | some z =>
    obtain ⟨r,q⟩ := z
    exact ⟨degreeGateWordPrepend (t.1,r.1) q.1,mem_biUnion.mpr ⟨t.1,t.2,mem_insert_of_mem
      (mem_biUnion.mpr ⟨r.1,r.2,mem_image_of_mem _ q.2⟩)⟩⟩

theorem degree_gate_direct_encode_bijective (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer) :
    Function.Bijective (degreeGateDirectEncode T d e p) := by
  constructor
  · rintro ⟨t,u⟩ ⟨t',u'⟩ h
    have h0 := congrArg Subtype.val h
    cases u with
    | none =>
      cases u' with
      | none =>
        have ht : t.1=t'.1 := congrArg Prod.snd h0
        have htt := Subtype.ext ht
        subst t'
        rfl
      | some u' =>
        exfalso
        have hh := congrArg Prod.fst h0
        change ([] : DegreeGateWord)=(t'.1,u'.1.1)::u'.2.1.1 at hh
        nomatch hh
    | some u =>
      cases u' with
      | none =>
        exfalso
        have hh := congrArg Prod.fst h0
        change (t.1,u.1.1)::u.2.1.1=([] : DegreeGateWord) at hh
        nomatch hh
      | some u' =>
        obtain ⟨x,z⟩ := u
        obtain ⟨y,w⟩ := u'
        change ((t.1,x.1)::z.1.1,z.1.2)=((t'.1,y.1)::w.1.1,w.1.2) at h0
        have hEq := Prod.mk.inj h0
        have hCons := List.cons.inj hEq.1
        have ht : t.1=t'.1 := congrArg Prod.fst hCons.1
        have htt := Subtype.ext ht
        subst t'
        have hx : x.1=y.1 := congrArg Prod.snd hCons.1
        have hxy := Subtype.ext hx
        subst y
        have hz : z=w := Subtype.ext (Prod.ext hCons.2 hEq.2)
        subst w
        rfl
  · intro z
    obtain ⟨t,ht,hZ⟩ := mem_biUnion.mp z.2
    rcases mem_insert.mp hZ with H|H
    · exact ⟨⟨⟨t,ht⟩,none⟩,Subtype.ext H.symm⟩
    · obtain ⟨r,hr,hR⟩ := mem_biUnion.mp H
      obtain ⟨q,hq,hqz⟩ := mem_image.mp hR
      exact ⟨⟨⟨t,ht⟩,some ⟨⟨r,hr⟩,⟨q,hq⟩⟩⟩,Subtype.ext hqz⟩

def degreeGateDirectIndexEquiv (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer) :
    DegreeGateDirectIndex T d e p ≃ {q // q∈degreeGateDirectRoster T (d+1) e p} :=
  Equiv.ofBijective _ (degree_gate_direct_encode_bijective T d e p)

theorem degree_gate_cover_direct_roster (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    c.roster.image (degreeGateCandidateCode c hc) =
      degreeGateDirectRoster T d (canonicalEdge u v) none := by
  intro c hc
  ext z
  have h := degree_gate_physical_ball_offers u v s0 T d z.1 z.2
  dsimp only at h
  rw [show z=(z.1,z.2) from rfl,degree_gate_direct_roster_spec]
  change z∈c.roster.image (degreeGateCandidateCode c hc) ↔
    DegreeGateWordOfferOK T (canonicalEdge u v) d z.1 z.2
  rw [←h]
  constructor
  · intro H
    obtain ⟨q,hq,hEq⟩ := mem_image.mp H
    exact ⟨q,hq,by simpa only [degreeGateCandidateCode,dite_eq_left hq] using hEq⟩
  · rintro ⟨q,hq,hEq⟩
    have hq' : q∈c.roster := hq
    exact mem_image.mpr ⟨q,hq',by rwa [degreeGateCandidateCode,dite_eq_left hq']⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
