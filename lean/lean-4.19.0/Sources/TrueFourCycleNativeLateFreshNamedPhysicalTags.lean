module

public import TrueFourCycleNativeRoutedBrace
public import TrueFourCycleNativeInitialFreshChart
@[expose] public section

/-! Existence of actual paid records for all named ordinals except
the bounded named pivot/seam. Each pair carries the one marking time
and the one correct complete hybrid replica selected by its positive
call. One is not allowed to decide after exposing its separate rows. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 6200000 in
theorem actual_opposite_named_paid_rows_retain_physical_tags
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (s₀ s₁ : Call Root g os B) (hSup₀ : supportedFocus s₀) (hSup₁ : supportedFocus s₁)
    (hF₀ : (physicalCall s₀).focus={coneSpoke v vs 0})
    (hF₁ : (physicalCall s₁).focus={coneSpoke v vs (Fin.last L)})
    (k₀ k₁ q : ℕ) (h₀q : k₀≤q+1) (h₁q : k₁≤q+1) (t₀ t₁ : ℝ)
    (X₀ Y₀ X₁ Y₁ : EffectiveScopedBase g os B ban→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path₀ path₁ : List (RealRoutedEffectiveAddress Root g os ban B))
    (row : HostEdge g→List (Address Unit g (trimOffers os ban) B))
    (hRow : ∀ e,row e⊆catalog (rootCall () {e})) :
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) ban
    ¬RawReach (X₀∘key) cat next k₀ (.inl s₀) t₀ →
    ¬RawReach (Y₀∘key) cat next k₀ (.inl s₀) t₀ →
    ¬RawReach (X₁∘key) cat next k₁ (.inl s₁) t₁ →
    ¬RawReach (Y₁∘key) cat next k₁ (.inl s₁) t₁ →
    PairedPivotPath (cat∘next) key target k₀ (X₀∘key) (Y₀∘key) t₀ (cat (.inl s₀)) path₀ →
    PairedPivotPath (cat∘next) key target k₁ (X₁∘key) (Y₁∘key) t₁ (cat (.inl s₁)) path₁ →
    ∃ (keep : Finset (Fin L)) (leg rep : keep→Bool)
      (o : keep→Address Root g os B) (tag : keep×Bool ↪ HostEdge g),
      (Finset.univ \ keep).card≤2 ∧
      (∀ j : keep,Sum.inl (o j)∈(if leg j then path₀ else path₁) ∧ (o j).2=τ j.val ∧
        (.inl (o j).2 : EffectiveScopedBase g os B ban)≠target) ∧
      (∀ j : keep,physicalFocus ((Finset.univ : Finset Bool).image (fun b=>tag (j,b)))=
        (physicalCall (nextCall (o j))).focus) ∧
      ∀ (j : keep) (b : Bool),
        let x := if leg j then X₀ else X₁
        let y := if leg j then Y₀ else Y₁
        let z := if rep j then x else y
        x (.inl (τ j.val))=y (.inl (τ j.val)) ∧
        privateRowPass (row (tag (j,b))) q (x (.inl (τ j.val)))
          (fun a=>z (.inr (tag (j,b),a))) := by
  classical
  intro cat next key hLX hLY hRX hRY hP₀ hP₁
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  obtain ⟨keep,leg,o,hMiss,hPaths,hDis⟩ :=
    opposite_routed_legs_choose_disjoint_nonpivot_named_arrivals hinit ban v vs hv τ hτ hBan
      s₀ s₁ hSup₀ hSup₁ hF₀ hF₁ k₀ k₁ t₀ t₁
      (X₀∘key) (Y₀∘key) (X₁∘key) (Y₁∘key) target path₀ path₁ hP₀ hP₁
  have hEx (j : keep) : ∃ (e f : HostEdge g) (b : Bool),
      let x := if leg j then X₀ else X₁
      let y := if leg j then Y₀ else Y₁
      let z := if b then x else y
      e≠f ∧ (nextCall (o j)).focus={e,f} ∧
      x (.inl (τ j.val))=y (.inl (τ j.val)) ∧
      privateRowPass (row e) q (x (.inl (τ j.val))) (fun a=>z (.inr (e,a))) ∧
      privateRowPass (row f) q (x (.inl (τ j.val))) (fun a=>z (.inr (f,a))) := by
    have h := (hPaths j).1
    rw [←(hPaths j).2.1]
    cases hL : leg j with
    | false =>
      simp only [hL,Bool.false_eq_true,ite_false] at h ⊢
      exact real_routed_named_path_mark_pays_two_original_singleton_rows hw ban
        k₁ q h₁q s₁ hSup₁ t₁ X₁ Y₁ target path₁ row hRow hRX hRY hP₁
        (o j) h (hPaths j).2.2
    | true =>
      simp only [hL,ite_true] at h ⊢
      exact real_routed_named_path_mark_pays_two_original_singleton_rows hw ban
        k₀ q h₀q s₀ hSup₀ t₀ X₀ Y₀ target path₀ row hRow hLX hLY hP₀
        (o j) h (hPaths j).2.2
  choose e f rep hE using hEx
  let T (z : keep×Bool) : HostEdge g := if z.2 then e z.1 else f z.1
  have hInj : Function.Injective T := by
    rintro ⟨i,b⟩ ⟨j,c⟩ heq
    have hF (z : keep×Bool) : (T z).val∈(physicalCall (nextCall (o z.1))).focus := by
      apply (physicalFocus_mem_iff _ _).mpr
      rw [(hE z.1).2.1]
      rcases z with ⟨j,b⟩
      cases b <;> simp [T]
    have hij : i=j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hDis i j hn) (hF (i,b))
        ((congrArg Subtype.val heq).symm ▸ hF (j,c))
    subst j
    exact Prod.ext rfl (by cases b <;> cases c <;> simp [T,(hE i).1,(hE i).1.symm] at heq ⊢)
  refine ⟨keep,leg,rep,o,⟨T,hInj⟩,hMiss,hPaths,?_,?_⟩
  · intro j
    change physicalFocus (Finset.univ.image (fun b=>T (j,b)))=_
    change _=physicalFocus (nextCall (o j)).focus
    congr 1
    rw [(hE j).2.1]
    ext p
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp [T]
    · rintro (rfl|rfl)
      · exact ⟨true,by simp [T]⟩
      · exact ⟨false,by simp [T]⟩
  · intro j b
    refine ⟨(hE j).2.2.1,?_⟩
    cases b with
    | false => exact (hE j).2.2.2.2
    | true => exact (hE j).2.2.2.1

end
end JSP960.TrueFourCycle

