module

public import TrueFourCycleNativeLateLongSixModes
public import TrueFourCycleNativeLateLongFreshScope
public import TrueFourCycleNativeLateFixedOldPinProjection
@[expose] public section

/-! Concrete physical key decoders for the two ends of a fixed
long chart. Mixed old rows are injective even at the raw level;
the mixed fresh reserve is injective at the effective address
level. These are different assertions. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {J K A P O : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def namedAndOrdinaryFreshKeys
    (ban : Finset Offer) (τ : J↪OfferType os)
    (e : HostEdge g) (a : K↪Address Unit g (trimOffers os ban) B) :
    J⊕K↪EffectiveScopedBase g os B ban := by
  refine ⟨Sum.elim (Sum.inl∘τ) (fun i=>.inr (e,a i)),?_⟩
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (τ.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (a.injective (congrArg Prod.snd (Sum.inr.inj h)))

theorem actual_named_and_ordinary_fresh_key_geometry
    [Fintype J]
    (ban : Finset Offer) (τ : J↪OfferType os)
    (e : HostEdge g) (a : K↪Address Unit g (trimOffers os ban) B)
    (r : J⊕K→Bool) (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (deep : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (hWord : ∀ j,addressGateWord (a j)<+:ter e ∧ ∃ v,(e,v)∈deep ∧ v<+:addressGateWord (a j)) :
    let key := namedAndOrdinaryFreshKeys ban τ e a
    let named := Finset.univ.image (fun i : J=>(τ i,r (.inl i)))
    (∀ p f,key p=.inl f → (f,r p)∈named) ∧
    ∀ p f b,key p=.inr (f,b) → addressGateWord b<+:ter f ∧
      ∃ v,(f,v)∈deep ∧ v<+:addressGateWord b := by
  classical
  intro key named
  constructor
  · rintro (i|i) f h
    · have hEq : τ i=f := Sum.inl.inj h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (fun u=>(u,r (.inl i))) hEq⟩
    · cases h
  · rintro (i|i) f b h
    · cases h
    · obtain ⟨he,ha⟩ := Prod.mk.inj (Sum.inr.inj h)
      rw [←he,←ha]
      exact hWord i

def namedAndOrdinaryOldPhysicalKeys
    (ban : Finset Offer) (named : J→RealKeys os Bool) (priv : K→RealKeys os Bool)
    (hN : Function.Injective (Prod.fst∘named)) (hP : Function.Injective (Prod.fst∘priv))
    (hN' : ∀ j,(named j).1.val∈ban) (hP' : ∀ j,(priv j).1.val∉ban) :
    J⊕K↪RealKeys os Bool :=
  ⟨Sum.elim named priv,old_named_and_private_raw_pin_map_is_injective ban named priv hN hP hN' hP'⟩

theorem combined_old_key_remains_raw_type_injective
    (ban : Finset Offer) (named : J→RealKeys os Bool) (priv : K→RealKeys os Bool)
    (hN : Function.Injective (Prod.fst∘named)) (hP : Function.Injective (Prod.fst∘priv))
    (hN' : ∀ j,(named j).1.val∈ban) (hP' : ∀ j,(priv j).1.val∉ban) :
    Function.Injective (Prod.fst∘namedAndOrdinaryOldPhysicalKeys ban named priv hN hP hN' hP') := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hN h)
  · exact (hP' j ((congrArg Subtype.val h) ▸ hN' i)).elim
  · exact (hP' i ((congrArg Subtype.val h).symm ▸ hN' j)).elim
  · exact congrArg Sum.inr (hP h)

theorem old_and_fresh_logical_clock_lists_are_jointly_injective
    [DecidableEq O] (read : Finset O) (old : A→O) (fresh : P→O)
    (hOld : Function.Injective old) (hFresh : Function.Injective fresh)
    (hRead : ∀ i,old i∈read) (hUn : ∀ i,fresh i∉read) :
    Function.Injective (Sum.elim old fresh) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hOld h)
  · change old i=fresh j at h
    exact (hUn j (h ▸ hRead i)).elim
  · change fresh i=old j at h
    exact (hUn i (h.symm ▸ hRead j)).elim
  · exact congrArg Sum.inr (hFresh h)

theorem distinct_named_pins_reverse_rank_implication
    {S : Type*} (r : S→ℕ) (x : S→ℝ) (hX : Function.Injective x)
    (hN : ∀ i j,x i<x j→ r j<r i) :
    ∀ i j,r i<r j→ x j<x i := by
  intro i j hr
  have hi : i≠j := fun h=>hr.ne (congrArg r h)
  rcases lt_trichotomy (x j) (x i) with h|h|h
  · exact h
  · exact (hi (hX h).symm).elim
  · exact (lt_asymm (hN _ _ h) hr).elim

end
end JSP960.TrueFourCycle

