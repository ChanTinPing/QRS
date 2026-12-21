module

public import TrueFourCycleNativeInitialWordCount
public import TrueFourCyclePreplantedDiagnosticSpread
@[expose] public section

/-! Only interior `L−1` labels of a fixed anchored link are free.
An immediate first-additional defect has two already named
endpoints, so its choice costs at most `(L+2)^2`, not another
birth slot. It still pays the full extra edge in prefix spread. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

def AnchoredCutLink (N L : ℕ) (a b : ℕ) :=
  {xs : Fin (L+1)↪ℕ // xs 0=a ∧ xs (Fin.last L)=b ∧ ∀ i,xs i < N}

def anchoredCutLinkInterior (N L : ℕ) (a b : ℕ) :
    AnchoredCutLink N L a b→Fin (L-1)→Fin N :=
  fun xs i=>⟨xs.val ⟨i.val+1,by have := i.isLt; omega⟩,xs.property.2.2 _⟩

theorem anchored_cut_link_interior_injective (N L a b : ℕ) :
    Function.Injective (anchoredCutLinkInterior N L a b) := by
  intro x y h
  apply Subtype.ext
  ext j
  by_cases h0 : j.val=0
  · have hj : j=0 := Fin.ext h0
    subst j
    exact x.property.1.trans y.property.1.symm
  by_cases hL : j.val=L
  · have hj : j=Fin.last L := Fin.ext hL
    subst j
    exact x.property.2.1.trans y.property.2.1.symm
  let i : Fin (L-1) := ⟨j.val-1,by have := j.isLt; omega⟩
  have hs : (⟨i.val+1,by have := i.isLt; omega⟩ : Fin (L+1))=j := by
    apply Fin.ext
    change j.val-1+1=j.val
    omega
  have hXY := congrArg Fin.val (congrFun h i)
  change x.val (⟨i.val+1,_⟩ : Fin (L+1))=y.val (⟨i.val+1,_⟩ : Fin (L+1)) at hXY
  rw [hs] at hXY
  exact hXY

theorem anchored_cut_link_card_bound (N L a b : ℕ) :
    Nat.card (AnchoredCutLink N L a b)≤N^(L-1) := by
  calc
    _ ≤ Nat.card (Fin (L-1)→Fin N) := Nat.card_le_card_of_injective _
      (anchored_cut_link_interior_injective N L a b)
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def initialExtraNamedPairs {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) : Finset Edge :=
  ((conePathVertices v xs)×ˢ(conePathVertices v xs)).image (fun z=>edge z.1 z.2)

theorem initial_extra_named_pairs_card {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠xs i) :
    (initialExtraNamedPairs v xs).card≤(L+2)^2 :=
  Finset.card_image_le.trans_eq (by rw [Finset.card_product,conePathVertices_card v xs hv,pow_two])

theorem canonical_initial_extra_belongs_named_pairs {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ) (f : Edge)
    (hF : f.1≤f.2) (h₁ : f.1∈conePathVertices v xs) (h₂ : f.2∈conePathVertices v xs) :
    f∈initialExtraNamedPairs v xs := by
  refine Finset.mem_image.mpr ⟨f,Finset.mem_product.mpr ⟨h₁,h₂⟩,?_⟩
  rcases f with ⟨x,y⟩
  simp [edge,min_eq_left hF,max_eq_right hF]

end
end JSP960.TrueFourCycle

