module

public import TrueFourCycleLongInjectiveRawWordLayers
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def longInjectiveMarkedWordLayer (T : Finset Offer) (m : ℕ) (e : Edge) (p : Option Offer) :
    Finset (DegreeGateWord×Offer) :=
  (longInjectiveWordLayer T m e p).biUnion fun W =>
    (degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)).image
      (fun τ=>(W,τ))

theorem longInjective_markedLayer_mem {T : Finset Offer} {d m : ℕ}
    {e : Edge} {p : Option Offer} {W : DegreeGateWord} {τ : Offer}
    (hw : DegreeGatePrivateWordOfferOK T e p d W τ) (hm : W.length=m) :
    (W,τ)∈longInjectiveMarkedWordLayer T m e p := by
  refine Finset.mem_biUnion.mpr ⟨W,?_ ,?_⟩
  · rw [←hm]
    exact (longInjective_mem_wordLayer T W e p).mpr hw.1
  · exact Finset.mem_image.mpr ⟨τ,Finset.mem_filter.mpr hw.2.2,rfl⟩

theorem longInjective_markedLayer_card (T : Finset Offer) (D : ℕ)
    (hRow : ∀ e p,(degreeGateFirstOffers T e p).card≤D) (m : ℕ) (e : Edge) (p : Option Offer) :
    (longInjectiveMarkedWordLayer T m e p).card≤(3*D)^m*D := by
  refine (card_biUnion_le_card_mul _ _ D fun W _=>?_).trans ?_
  · exact Finset.card_image_le.trans (hRow _ _)
  · exact Nat.mul_le_mul_right _ (longInjective_wordLayer_card T D hRow m e p)

def longInjectiveRawPairCover (T : Finset Offer) (e : Edge) (p : Option Offer)
    (k a b : ℕ) : Finset ((DegreeGateWord×Offer)×(DegreeGateWord×Offer)) :=
  (longInjectiveWordLayer T k e p).biUnion fun P =>
    let ep := degreeGateWordEnd e P
    (degreeGateFirstOffers T ep (degreeGateWordLast p P)).biUnion fun t =>
      (degreeGateFirstChildren ep t).biUnion fun x =>
        (degreeGateFirstChildren ep t).biUnion fun y =>
          ((longInjectiveMarkedWordLayer T a x (some t)).product
            (longInjectiveMarkedWordLayer T b y (some t))).image fun z =>
              ((P++(t,x)::z.1.1,z.1.2),(P++(t,y)::z.2.1,z.2.2))

/-- Count all original admissible ordered records sharing this physical
positive occurrence. Equality of the two terminal types is not needed
for the upper bound. The final shared offer is paid once, even when its
two outgoing child edges differ. -/
theorem longInjective_rawPairCover_mem (T : Finset Offer) (e : Edge) (p : Option Offer)
    (d k a b : ℕ) (W V : DegreeGateWord) (τ ψ : Offer)
    (hW : (W,τ)∈degreeGateDirectRoster T d e p)
    (hV : (V,ψ)∈degreeGateDirectRoster T d e p)
    (hL : W.length=k+1+a) (hR : V.length=k+1+b)
    (hC : DegreeGateSharedIndex W V k) :
    ((W,τ),(V,ψ))∈longInjectiveRawPairCover T e p k a b := by
  obtain ⟨P,t,x,y,A,B,hP,rfl,rfl⟩ := longInjective_last_common_raw_step W V k hC
  have hW' := (degree_gate_direct_roster_spec T d e p _ τ).mp hW
  have hV' := (degree_gate_direct_roster_spec T d e p _ ψ).mp hV
  let ep := degreeGateWordEnd e P
  let pp := degreeGateWordLast p P
  obtain ⟨hPre,hLeft⟩ := (degree_gate_allowed_word_append T e p P ((t,x)::A)).mp hW'.1
  have hRight := ((degree_gate_allowed_word_append T e p P ((t,y)::B)).mp hV'.1).2
  obtain ⟨ht,htp,htE,hx,hxN,hA⟩ := hLeft
  obtain ⟨_,_,_,hy,hyN,hB⟩ := hRight
  have hAL : A.length=a := by simp [hP] at hL; omega
  have hBL : B.length=b := by simp [hP] at hR; omega
  have rem (z : Edge) (C : DegreeGateWord) (u : Offer)
      (hC' : degreeGateAllowedWord T z (some t) C)
      (h0 : DegreeGatePrivateWordOfferOK T e p d (P++(t,z)::C) u) :
      DegreeGatePrivateWordOfferOK T z (some t) d C u := by
    refine ⟨hC',?_ ,h0.2.2.1,?_ ,?_⟩
    · have hd := h0.2.1
      simp only [List.length_append,List.length_cons] at hd
      omega
    · have hp := h0.2.2.2.1
      rw [degree_gate_word_last_append p P ((t,z)::C),
        show (t,z)::C=[(t,z)]++C by rfl,degree_gate_word_last_append _ [(t,z)] C] at hp
      exact hp
    · have h := h0.2.2.2.2
      rw [degree_gate_word_end_append e P ((t,z)::C),
        show (t,z)::C=[(t,z)]++C by rfl,degree_gate_word_end_append _ [(t,z)] C] at h
      exact h
  exact Finset.mem_biUnion.mpr ⟨P,hP ▸ (longInjective_mem_wordLayer T P e p).mpr hPre,
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,htp,htE⟩,
      Finset.mem_biUnion.mpr ⟨x,Finset.mem_erase.mpr ⟨hxN,List.mem_toFinset.mpr hx⟩,
        Finset.mem_biUnion.mpr ⟨y,Finset.mem_erase.mpr ⟨hyN,List.mem_toFinset.mpr hy⟩,
          Finset.mem_image.mpr ⟨((A,τ),(B,ψ)),Finset.mem_product.mpr
            ⟨longInjective_markedLayer_mem (rem x A τ hA hW') hAL,
              longInjective_markedLayer_mem (rem y B ψ hB hV') hBL⟩,rfl⟩⟩⟩⟩⟩

theorem longInjective_rawPairCover_card (T : Finset Offer) (D : ℕ)
    (hRow : ∀ e p,(degreeGateFirstOffers T e p).card≤D) (e : Edge) (p : Option Offer)
    (k a b : ℕ) :
    (longInjectiveRawPairCover T e p k a b).card ≤ 9*D^3*(3*D)^(k+a+b) := by
  let J := ((3*D)^a*D)*((3*D)^b*D)
  have hChild (f : Edge) (t : Offer) : (degreeGateFirstChildren f t).card≤3 := by
    exact Finset.card_erase_le.trans (by simpa [Offer.edges] using List.toFinset_card_le t.edges)
  unfold longInjectiveRawPairCover
  calc
    _ ≤ (longInjectiveWordLayer T k e p).card * (D*(3*(3*J))) := by
      refine card_biUnion_le_card_mul _ _ _ fun P _=>?_
      refine (card_biUnion_le_card_mul _ _ (3*(3*J)) fun t _=>?_).trans
        (Nat.mul_le_mul_right _ (hRow _ _))
      refine (card_biUnion_le_card_mul _ _ (3*J) fun x _=>?_).trans
        (Nat.mul_le_mul_right _ (hChild _ _))
      refine (card_biUnion_le_card_mul _ _ J fun y _=>?_).trans
        (Nat.mul_le_mul_right _ (hChild _ _))
      refine Finset.card_image_le.trans ?_
      refine (Finset.card_product (longInjectiveMarkedWordLayer T a x (some t))
        (longInjectiveMarkedWordLayer T b y (some t))).le.trans ?_
      exact Nat.mul_le_mul (longInjective_markedLayer_card T D hRow a _ _)
        (longInjective_markedLayer_card T D hRow b _ _)
    _ ≤ (3*D)^k*(D*(3*(3*J))) :=
      Nat.mul_le_mul_right _ (longInjective_wordLayer_card T D hRow k e p)
    _ = _ := by
      unfold J
      rw [pow_add,pow_add]
      ring

#print axioms longInjective_rawPairCover_mem
#print axioms longInjective_rawPairCover_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
