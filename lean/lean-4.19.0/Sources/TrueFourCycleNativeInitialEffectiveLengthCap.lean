module

public import TrueFourCycleNativeInitialBannedRows
@[expose] public section

/-! Only links of length no greater than the sum of the active
route fuels can contribute to the finite effective telescope.
This length gate holds before discarding raw overflows, so an
overflow probability is not summed over arbitrary giant cores. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem active_actual_endpoint_leg_lengths_control_full_link
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (target : EffectiveScopedBase g os B ban)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x target)
    (hF : ∀ b,(physicalCall (leg b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)}) :
    L≤(leg true).depth+(leg false).depth := by
  classical
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let x₁ (b : Bool) (z : RealRoutedEffectiveAddress Root g os ban B) :=
    x (key z,(leg b).sx (key z))
  let x₂ (b : Bool) (z : RealRoutedEffectiveAddress Root g os ban B) :=
    x (key z,(leg b).sy (key z))
  let A := (leg true).path
  let C := (leg false).path
  have hF₀ : (physicalCall (leg true).root).focus={coneSpoke v vs 0} := hF true
  have hF₁ : (physicalCall (leg false).root).focus={coneSpoke v vs (Fin.last L)} := hF false
  have hFull := opposite_actual_routed_pivotal_paths_cover_all_named_gates hinit ban v vs hv τ hτ hBan
      (leg true).root (leg false).root (leg true).focus (leg false).focus hF₀ hF₁
      (leg true).depth (leg false).depth (leg true).cutoff (leg false).cutoff
      (x₁ true) (x₂ true) (x₁ false) (x₂ false) target A C (leg true).route (leg false).route
  let ks := ((A++C).map key).toFinset
  have hIncl : (Finset.univ.image (fun j=>key (.inl ((leg true).root,τ j))))⊆ks := by
    intro T hT
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨a,ha,he⟩ := hFull j
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨.inl a,ha,congrArg Sum.inl he⟩)
  have hSize : (Finset.univ.image (fun j=>key (.inl ((leg true).root,τ j)))).card=L := by
    change (Finset.univ.image (fun j=>(.inl (τ j) : EffectiveScopedBase g os B ban))).card=L
    rw [Finset.card_image_of_injective _ (fun i j (h : (.inl (τ i) : EffectiveScopedBase g os B ban)=.inl (τ j))=>
      named_cone_offers_distinct v vs hv τ hτ (Sum.inl.inj h))]
    simp
  have hA := paired_pivot_path_length_le_depth _ _ _ (leg true).depth _ _ _ _ _ (leg true).route
  have hC := paired_pivot_path_length_le_depth _ _ _ (leg false).depth _ _ _ _ _ (leg false).route
  calc
    L ≤ ks.card := hSize.symm.trans_le (Finset.card_le_card hIncl)
    _ ≤ ((A++C).map key).length := List.toFinset_card_le _
    _ = A.length+C.length := by simp
    _ ≤ _ := Nat.add_le_add hA hC

end
end JSP960.TrueFourCycle

