module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualInjectiveSector
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRepeatSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

abbrev DegreeGateHostMarkedObject := (ℕ×ℕ)×(DegreeGateWord×DegreeGateWord)×Offer

def degreeGateCountDecode {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (D : ℕ → Bool) (b : Bool) (Z : List ℕ)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) (t : Offer) : DegreeGateHostMarkedObject :=
  let e := degreeGateCountRoot I
  if h : ∃ pair, degreeGateForkMatches A e l r k D b Z O pair then
    (e,h.choose,t)
  else (e,([],[]),t)

theorem degree_gate_count_decode_exact {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (hk : k ≤ l) (D : ℕ → Bool) (b : Bool) (Z : List ℕ)
    (hAll : ∀ i < l+(r-k), i ∈ Z) (O : List ℕ)
    (I : DegreeGatePlanLabels N s) (t : Offer) (V W : DegreeGateWord)
    (h : degreeGateForkMatches A (degreeGateCountRoot I) l r k D b Z O (V,W)) :
    degreeGateCountDecode A l r k D b Z I O t = (degreeGateCountRoot I,(V,W),t) := by
  unfold degreeGateCountDecode
  dsimp only
  rw [dite_eq_left (show ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b Z O pair from ⟨(V,W),h⟩)]
  let H : ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b Z O pair := ⟨(V,W),h⟩
  have hu := degree_gate_fork_generic_match_unique A (degreeGateCountRoot I) l r k hk D b Z hAll O
    H.choose.1 H.choose.2 V W (by simpa only [Prod.eta] using H.choose_spec) h
  exact Prod.ext rfl (Prod.ext (Prod.ext hu.1 hu.2) rfl)

theorem degree_gate_finite_decode_union_bound
    {α β γ : Type*} (F : Finset α) (X : Finset β) (J : β → Finset γ)
    (decode : β → γ → α)
    (h : ∀ a∈F, ∃ x∈X, ∃ y∈J x, decode x y=a) :
    F.card ≤ ∑ x∈X, (J x).card := by
  have hS : F ⊆ X.biUnion (fun x => (J x).image (decode x)) := by
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := h a ha
    exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩
  refine (card_le_card hS).trans ((card_biUnion_le (s:=X) (t:=fun x => (J x).image (decode x))).trans ?_)
  exact sum_le_sum fun _ _ => card_image_le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
