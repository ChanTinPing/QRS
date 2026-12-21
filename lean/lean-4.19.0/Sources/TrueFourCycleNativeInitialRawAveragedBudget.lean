module

public import TrueFourCycleNativeInitialEffectiveLengthCap
public import TrueFourCycleNativeEffectiveRoutedRawGuard
public import TrueFourCycleDepthStrength
@[expose] public section

/-! Before any raw-cutoff condition, two effective active
endpoints at depth d can cover at most 2d named gates. On that
same finite domain the literal doubled-catalogue raw tail can
pay the entire preplanted link multiplicity, not just one
arbitrarily fixed preplant. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem raw_overflow_effective_core_length_cap_from_two_routes
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (s₀ s₁ : Call Root g os B) (hSup₀ : supportedFocus s₀) (hSup₁ : supportedFocus s₁)
    (hF₀ : (physicalCall s₀).focus={coneSpoke v vs 0})
    (hF₁ : (physicalCall s₁).focus={coneSpoke v vs (Fin.last L)})
    (k₀ k₁ : ℕ) (t₀ t₁ : ℝ)
    (l₀ r₀ l₁ r₁ : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (A C : List (RealRoutedEffectiveAddress Root g os ban B))
    (h₀ : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k₀ l₀ r₀ t₀ (realRoutedEffectiveCatalogue ban (.inl s₀)) A)
    (h₁ : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k₁ l₁ r₁ t₁ (realRoutedEffectiveCatalogue ban (.inl s₁)) C) :
    L≤k₀+k₁ := by
  classical
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hFull := opposite_actual_routed_pivotal_paths_cover_all_named_gates hinit ban v vs hv τ hτ hBan
      s₀ s₁ hSup₀ hSup₁ hF₀ hF₁ k₀ k₁ t₀ t₁ l₀ r₀ l₁ r₁ target A C h₀ h₁
  let ks := ((A++C).map key).toFinset
  let full (j : Fin L) : EffectiveScopedBase g os B ban := .inl (τ j)
  have hI : Function.Injective full := fun _ _ h=>named_cone_offers_distinct v vs hv τ hτ (Sum.inl.inj h)
  have hIncl : Finset.univ.image full⊆ks := by
    intro T hT
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨a,ha,he⟩ := hFull j
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨.inl a,ha,congrArg Sum.inl he⟩)
  have hSize : (Finset.univ.image full).card=L := by
    rw [Finset.card_image_of_injective _ hI]
    simp
  have hA := paired_pivot_path_length_le_depth _ _ _ k₀ _ _ _ _ _ h₀
  have hC := paired_pivot_path_length_le_depth _ _ _ k₁ _ _ _ _ _ h₁
  calc
    L ≤ ks.card := hSize.symm.trans_le (Finset.card_le_card hIncl)
    _ ≤ ((A++C).map key).length := List.toFinset_card_le _
    _ = A.length+C.length := by simp
    _ ≤ _ := Nat.add_le_add hA hC

theorem tail_after_covering_two_depths_pays_full_effective_length_roster
    {N B T A P γ δ : ℝ} (hN : 1≤N) (hB : 0≤B) (hT : 0≤T)
    (hCard : T≤N^δ) {d : ℕ} (hd : 0<d)
    (hDeep : 3*B*N^γ≤(d:ℝ)) (hGap : A+P≤(γ-2*δ)*(d:ℝ)) :
    N^P * T^(2*d) * (B^d/(d.factorial:ℝ))≤N^(-A) := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hCard (2*d)) (by positivity))
      (by positivity)).trans ?_
  exact raw_tail_pays_effective_multiplicity (K:=2) (β:=δ) hN hB hd hDeep (by simpa using hGap)

end
end JSP960.TrueFourCycle

