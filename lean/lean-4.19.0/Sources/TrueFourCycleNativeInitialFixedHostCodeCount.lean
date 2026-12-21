module

public import TrueFourCycleNativeInitialNamedSeamEncoder
@[expose] public section

/-! Finite decoded initial-sector roster. A code consists of
two orientation bits, the local named portfolio, and either
a named pivot or an attachment with one actual private word.
There is no extra label factor for the pivot: a private word
determines its last address on this fixed typed catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L : ℕ}

abbrev ExistingInitialLinkPort (g : Graph) (v : ℕ) (xs : Fin (L+1)↪ℕ) :=
  {e : HostEdge g // e.val∈conePathCore v xs}

def existingInitialLinkWords (ban : Finset Offer) (B : ℕ)
    (e : HostEdge g) (k : ℕ) : Finset (List (OfferType (trimOffers os ban))) :=
  boundedCatalogueWords catalog nextCall Prod.snd (rootCall (L:=B) () {e}) k

def EffectiveInitialMarkedCodes (g : Graph) (os : List Offer) (B : ℕ) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (k : ℕ) :=
  (Bool×Bool) ×
    (namedLinePortfolio (actualDirectionalHostTags (g:=g) v xs)) ×
      (Fin L ⊕ (Σ e : ExistingInitialLinkPort g v xs,
        ↥(existingInitialLinkWords (os:=os) ban B e.val k)))

set_option maxHeartbeats 4200000 in
theorem actual_initial_marked_code_count
    (ban : Finset Offer) (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (k D : ℕ)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hw).offers e).card≤D)
    (hD : 0<D) :
    Nat.card (EffectiveInitialMarkedCodes g os B ban v xs k)≤4*5^L*(3*L+2)*(3*D)^k := by
  classical
  let Ports := ExistingInitialLinkPort g v xs
  let W (e : Ports) := ↥(existingInitialLinkWords (os:=os) ban B e.val k)
  letI (i : Fin L) : Fintype (optionalNamedSite (actualDirectionalHostTags (g:=g) v xs i)) := Fintype.ofFinite _
  letI : Fintype (namedLinePortfolio (actualDirectionalHostTags (g:=g) v xs)) :=
    inferInstanceAs (Fintype (∀ i : Fin L,optionalNamedSite (actualDirectionalHostTags (g:=g) v xs i)))
  have hPorts : Fintype.card Ports≤2*L+2 := by
    rw [←Nat.card_eq_fintype_card]
    exact count_physical_ports_within_declared_core (g:=g) v xs hv hL
  have hWords (e : Ports) : Fintype.card (W e)≤(3*D)^k := by
    change _ ≤ _
    rw [Fintype.card_coe]
    exact actual_private_catalogue_word_count hw D hW k
      (rootCall (L:=B) () {e.val}) (by change ({e.val}:Finset (HostEdge g)).card≤1; simp)
  have hJoint : Fintype.card (Σ e : Ports,W e)≤(2*L+2)*(3*D)^k := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Ports,(3*D)^k := Finset.sum_le_sum (fun e _=>hWords e)
      _ = Fintype.card Ports*(3*D)^k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hPorts
  have hName : Fintype.card (namedLinePortfolio (actualDirectionalHostTags (g:=g) v xs))≤5^L := by
    rw [←Nat.card_eq_fintype_card]
    have h := named_line_portfolio_card_le (actualDirectionalHostTags (g:=g) v xs)
      (fun i b=>actual_direction_host_tags_card v xs i b)
    simpa only [Fintype.card_fin] using h
  have hPos : 1≤(3*D)^k := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos (by decide : 0<3) hD) _)
  have hP : L+Fintype.card (Σ e : Ports,W e)≤(3*L+2)*(3*D)^k := by
    rw [show 3*L+2=L+(2*L+2) by omega,Nat.add_mul]
    simpa only [Nat.mul_one] using Nat.add_le_add (Nat.mul_le_mul_left L hPos) hJoint
  unfold EffectiveInitialMarkedCodes
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
  norm_num
  simpa [Nat.mul_assoc,Fintype.card_sigma,W] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul hName hP)

end
end JSP960.TrueFourCycle

