module

public import BookPrivateCavitySameMStaticUniformEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*}

def rootPairDisjoint (p q : Bool↪V) : Prop := ∀ b c,p b≠q c

def splitRootEmbedding (f : (Bool×Bool)↪V) (side : Bool) : Bool↪V :=
  ⟨fun b=>f (side,b),fun _ _ h=>congrArg Prod.snd (f.injective h)⟩

theorem splitRootEmbedding_disjoint (f : (Bool×Bool)↪V) :
    rootPairDisjoint (splitRootEmbedding f false) (splitRootEmbedding f true) := by
  intro b c h
  exact Bool.noConfusion (congrArg Prod.fst (f.injective h))

def splitFourRootEquiv : ((Bool×Bool)↪V) ≃
    {q : (Bool↪V)×(Bool↪V) // rootPairDisjoint q.1 q.2} where
  toFun f := ⟨(splitRootEmbedding f false,splitRootEmbedding f true),splitRootEmbedding_disjoint f⟩
  invFun q := ⟨fun bc=>if bc.1 then q.1.2 bc.2 else q.1.1 bc.2,by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    cases a <;> cases c
    · exact congrArg (fun x=>(false,x)) (q.1.1.injective h)
    · exact (q.2 b d h).elim
    · exact (q.2 d b h.symm).elim
    · exact congrArg (fun x=>(true,x)) (q.1.2.injective h)⟩
  left_inv f := by ext ⟨a,b⟩; cases a <;> rfl
  right_inv q := by apply Subtype.ext; apply Prod.ext <;> ext b <;> rfl

variable [Fintype V] [DecidableEq V]

noncomputable def badRootOverlap (p q : Bool↪V) : Bool := by
  classical exact decide (¬rootPairDisjoint p q)

omit [Fintype V] [DecidableEq V] in
theorem badRootOverlap_symm (p q : Bool↪V) : badRootOverlap p q=badRootOverlap q p := by
  unfold badRootOverlap
  have h : rootPairDisjoint p q↔rootPairDisjoint q p := by
    constructor <;> intro h b c he <;> exact h c b he.symm
  simp [h]

theorem badRootOverlap_card_le (p : Bool↪V) :
    (excludedPairRoster badRootOverlap p).card≤4*Fintype.card V := by
  classical
  let S (a b : Bool) : Finset (Bool↪V) := Finset.univ.filter (fun q=>q b=p a)
  have hS (a b : Bool) : (S a b).card≤Fintype.card V := by
    apply Finset.card_le_card_of_injOn (fun q=>q (!b)) (t:=Finset.univ)
    · simp
    · intro q hq r hr he
      have hs : q b=r b := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
      ext c
      cases b <;> cases c <;> first | exact hs | exact he
  have hSub : excludedPairRoster badRootOverlap p⊆((S false false∪S false true)∪(S true false∪S true true)) := by
    intro q hq
    have hh : ¬rootPairDisjoint p q := by
      simpa [badRootOverlap] using (Finset.mem_filter.mp hq).2
    unfold rootPairDisjoint at hh
    push Not at hh
    obtain ⟨a,b,h⟩ := hh
    cases a <;> cases b <;> simp [S,h.symm]
  have h₁ := Finset.card_union_le (S false false) (S false true)
  have h₂ := Finset.card_union_le (S true false) (S true true)
  have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have h00 := hS false false
  have h01 := hS false true
  have h10 := hS true false
  have h11 := hS true true
  omega

end JSP960.BookPrivateCavity.SameM
