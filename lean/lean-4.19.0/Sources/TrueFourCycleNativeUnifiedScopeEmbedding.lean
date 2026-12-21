module

public import TrueFourCycleNativeNamedFreshCompetitors
public import TrueFourCycleNativeRetainedTaggedCones
@[expose] public section

/-! Compile one genuine keyed bank for all retained competitors
and for both kinds of pins. Named core coordinates are literally
different from every ordinary private cone coordinate. Private
pins avoid the cones by terminal-word exclusion. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {P I Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
variable (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B

theorem scope_private_pins_avoid_cone
    (a b : Addr) (h : b∉Cone a) :
    ∀ q∈Cone a, (.inr (b.1.root,unitAddressOfTagged b) : EffectiveScopedBase g os B ban)
      ≠ .inr (q.1.root,unitAddressOfTagged q) := by
  intro q hQ he
  have he' := Sum.inr.inj he
  have hAddr : b=q := by
    exact congrArg Prod.fst ((taggedAttachmentScopeEmbedding (Rep:=Unit) ban).injective
      (show taggedAttachmentScopeEmbedding ban (b,())=taggedAttachmentScopeEmbedding ban (q,()) from by
        change ((.inr (b.1.root,unitAddressOfTagged b) : EffectiveScopedBase g os B ban),())=
          (.inr (q.1.root,unitAddressOfTagged q),())
        rw [he]))
  exact h (hAddr.symm ▸ hQ)

def decodedScopeBankEmbedding (a : I→Addr)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (pin : P↪EffectiveScopedBase g os B ban) (rPin : P→Rep) (rSide : I→Addr→Rep)
    (hAvoid : ∀ p i q,q∈Cone (a i)→pin p≠.inr (q.1.root,unitAddressOfTagged q)) :
    P⊕(Σ i,{q // q∈Cone (a i)})↪ScopeKeys g os B ban Rep :=
  ⟨Sum.elim (fun p=>(pin p,rPin p))
      (fun w=>taggedAttachmentScopeEmbedding ban (w.2.val,rSide w.1 w.2.val)),by
    intro s t h
    cases s with
    | inl p =>
      cases t with
      | inl q => exact congrArg Sum.inl (pin.injective (congrArg Prod.fst h))
      | inr w => exact (hAvoid p w.1 w.2.val w.2.property (congrArg Prod.fst h)).elim
    | inr u =>
      cases t with
      | inl q => exact (hAvoid q u.1 u.2.val u.2.property (congrArg Prod.fst h.symm)).elim
      | inr v =>
        obtain ⟨i,x⟩ := u
        obtain ⟨j,y⟩ := v
        have hP := (taggedAttachmentScopeEmbedding ban).injective h
        have hQ : x.val=y.val := congrArg (fun z : Addr×Rep=>z.1) hP
        have hI : i=j := by
          by_contra hn
          exact Set.disjoint_left.mp (hDis hn) x.property (hQ.symm ▸ y.property)
        subst j
        exact congrArg Sum.inr (congrArg (Sigma.mk i) (Subtype.ext hQ))⟩

def decodedUnreadBankEmbedding (a : I→Addr)
    (hDis : Pairwise (fun i j=>Disjoint (Cone (a i)) (Cone (a j))))
    (pin : P↪EffectiveScopedBase g os B ban) (rPin : P→Rep) (rSide : I→Addr→Rep)
    (hAvoid : ∀ p i q,q∈Cone (a i)→pin p≠.inr (q.1.root,unitAddressOfTagged q))
    (read : Finset (ScopeKeys g os B ban Rep))
    (hPin : ∀ p,(pin p,rPin p)∉read)
    (hRows : ∀ i q,q∈Cone (a i)→taggedAttachmentScopeEmbedding ban (q,rSide i q)∉read) :
    P⊕(Σ i,{q // q∈Cone (a i)})↪{q // q∉read} :=
  ⟨fun z=>⟨decodedScopeBankEmbedding ban a hDis pin rPin rSide hAvoid z,by
      cases z with
      | inl p => exact hPin p
      | inr w => exact hRows w.1 w.2.val w.2.property⟩,
    fun _ _ h=>(decodedScopeBankEmbedding ban a hDis pin rPin rSide hAvoid).injective (congrArg Subtype.val h)⟩

end
end JSP960.TrueFourCycle

