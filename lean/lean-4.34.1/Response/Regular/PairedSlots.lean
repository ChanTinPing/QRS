module

public import Response.Regular.HardView
public import Response.Regular.AffinePins
public import Response.Regular.Gibbs
@[expose] public section

noncomputable section
namespace Response.Regular
variable {ι A B Γ Δ D : Type*} [Fintype ι] [DecidableEq A] [DecidableEq B]
variable {R : PinRule ι A Γ} {S : PinRule ι B Δ}

theorem PinView.card_le (V : PinView R) (g : Γ) :
    ∑ i, (V.atSlot g i).card ≤ (V.selected g).card := by
  have h : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (V.atSlot g) := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun c a b => ne (V.unique g i j c a b)
  rw [← Finset.card_biUnion h]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => V.subset g i)

def pairedSlots (V : PinView R) (W : PinView S) (x : Γ × Δ) (i : ι) :=
  (V.atSlot x.1 i,W.atSlot x.2 i)

def pinArity (s : Finset A × Finset B) := s.1.card + s.2.card

theorem paired_slots_limit (V : PinView R) (W : PinView S) (x : Γ × Δ) :
    ∑ i, pinArity (pairedSlots V W x i) ≤ (V.selected x.1).card + (W.selected x.2).card := by
  simp only [pinArity,pairedSlots,Finset.sum_add_distrib]
  exact Nat.add_le_add (V.card_le x.1) (W.card_le x.2)

def slotStamp (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B) (b : D) :=
  (stamp I (π b),stamp J (σ b))

def stampMass (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) (b : D) :=
  mixedDifference (f b) (decide (π b ∈ I)) (decide (σ b ∈ J))

theorem site_as_fiber [Fintype D] (V : PinView R) (W : PinView S)
    (π : D → A) (σ : D → B) (f : ι → D → Bool → Bool → ℝ)
    (u : Γ) (v : Δ) (i : ι) :
    let I := V.selected u
    let J := W.selected v
    siteSum R S π σ f u v i =
      fiber (slotStamp π σ I J) (stampMass π σ I J (f i)) (pairedSlots V W (u,v) i) := by
  intro I J
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pairSite,V.permit,W.permit,V.flag,W.flag,slotStamp,pairedSlots,Prod.mk.injEq,I,J]
  by_cases a : stamp (V.selected u) (π b) = V.atSlot u i
  · by_cases c : stamp (W.selected v) (σ b) = W.atSlot v i
    · rw [ite_eq_left a,ite_eq_left c,ite_eq_left ⟨a,c⟩,one_mul,one_mul,← a,← c]
      simp [stampMass,mem_stamp]
    · simp [c]
  · simp [a]

end Response.Regular
