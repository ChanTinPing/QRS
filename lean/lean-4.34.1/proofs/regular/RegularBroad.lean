module

public import RegularDisjoint
public import RegularPairTiltSupport
public import RegularPlantedTotal
@[expose] public section

/-! A finite packing inequality for the low-overlap pairs of retained
messages and the rejected portion of the two-copy window. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

open Equiv
open Real
variable {k d m n : ℕ} (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1))
    (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b)) (σ : Perm (Fin m × Bool))
    (tilt : ℕ → (Star k (d+1) → ℕ) → ℝ)
    (tilt₂ : ℕ → (Star k (d+1) × Star k (d+1) → ℕ) → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop)

variable {p t δ : ℝ} {η : ℕ → ℝ}

theorem inside_single (g : FixedInput (Fin k) d p) (ht : 0 < t)
    (central : Central (d:=d+1) tilt (starLaw p)) :
    ∀ᶠ n in admissible (d+1), ∀ x : Fin n → Star k (d+1),
      tilt n (histogram x) ≠ 0 → x ∈ Low.inside (Fin n) k d p t := by
  have H : ∀ᶠ n in admissible (d+1), ∀ w : GoodWord (Fin k) (d+1),
      ∀ x : Fin n → Star k (d+1), tilt n (histogram x) ≠ 0 →
        starLaw p w.val ≤ exp t * ((histogram x w.val : ℝ)/n) ∧
        (histogram x w.val : ℝ)/n ≤ exp t * starLaw p w.val := by
    refine eventually_all.mpr fun w => ?_
    have pos : 0 < starLaw p w.val := by
      rw [starLaw, ite_eq_left w.property]
      exact div_pos (prod_pos fun i _ => g.letter (w.val i)) g.star_pos
    have a := mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))) pos
    have b := mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr ht)) pos
    filter_upwards [central w.val _ (lt_min a b)] with n hn x hx
    obtain ⟨l,r⟩ := lt_min_iff.mp (hn x hx)
    constructor
    · have h := (abs_lt.mp l).1
      rw [exp_neg] at h
      rw [← inv_mul_le_iff₀ (exp_pos t)]
      linarith
    · linarith [(abs_lt.mp r).2]
  filter_upwards [H] with n hn x hx
  exact mem_filter.mpr ⟨mem_univ _,fun w => by rw [Fintype.card_fin]; exact hn w x hx⟩

def Broad (k d n : ℕ) (p t : ℝ) (φ : Fin m × Bool ≃ socket n (d+1)) (σ : Perm (Fin m × Bool)) :=
  messageFamily φ (Low.inside (Fin n) k d p t) σ

theorem in_broad (x : Fin n → Star k (d+1)) (pair : pairedTape φ σ x) (ok : viable x)
    (inside : x ∈ Low.inside (Fin n) k d p t) : outTape x ∈ Broad k d n p t φ σ := by
  exact mem_filter.mpr ⟨mem_univ _,pair.symm ▸ inside,_,paired_valid φ σ x ok pair⟩

theorem pair_viable (y : Fin n → Star k (d+1) × Star k (d+1))
    (h : pairTilt k d p η n (histogram y) ≠ 0) :
    viable (Prod.fst ∘ y) ∧ viable (Prod.snd ∘ y) := by
  obtain ⟨x,rfl⟩ := windowTilt_preimage (wordsEmbedding k d) _ _ y h
  exact ⟨fun i => (x i).1.property,fun i => (x i).2.property⟩

theorem packing (g : FixedInput (Fin k) d p) (ht : 0 < t) (large : (k:ℝ)⁻¹ < 5*δ)
    (central : Central (d:=d+1) tilt (starLaw p)) (small : Tendsto η (admissible (d+1)) (𝓝 0))
    (ok : ∀ᶠ n in admissible (d+1), ∀ x : Fin n → Star k (d+1),
      tilt n (histogram x) ≠ 0 → viable x) :
    ∀ᶠ n in admissible (d+1), ∀ {m : ℕ} (φ : Fin m × Bool ≃ socket n (d+1)),
      (∀ a b, τ n (φ (a,b)) = φ (a,!b)) → ∀ σ : Perm (Fin m × Bool),
      let G := groupedNet φ σ
      let S := survivors τ tilt good (φ.permCongr σ)
      let T := missing τ (pairTilt k d p η) (φ.permCongr σ)
      (Twin.low G S δ).card + T.card ≤ (Twin.low G (Broad k d n p t φ σ) δ).card := by
  filter_upwards [inside_single tilt g ht central,ok,pairTilt_inside g inf_le_left small ht,
    pairTilt_hardOverlap g inf_le_left small large] with n ins v paired bound
  intro m φ hτ σ G S T
  have sub : S ⊆ Broad k d n p t φ σ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨pair,h⟩ := tape_retained τ φ hτ σ tilt good x hx
    exact in_broad φ σ x pair (v x h) (ins x h)
  let F := T.image decodePair
  have card : F.card = T.card := card_image_of_injOn (missing_inj τ φ hτ σ _)
  have dis : Disjoint (Twin.low G S δ) F := by
    refine disjoint_left.mpr fun z hz hf => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact disjoint_pair τ φ hτ σ tilt _ good hy (mem_filter.mp hz).1
  rw [← card, ← card_union_of_disjoint dis]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨mem,cap⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨product_subset_product sub sub mem,cap⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨a,b,c⟩ := tape_double τ φ hτ σ (pairTilt k d p η) y (mem_filter.mp hy).2.1
  obtain ⟨l,r⟩ := paired y c
  obtain ⟨vl,vr⟩ := pair_viable y c
  refine mem_filter.mpr ⟨mem_product.mpr ⟨in_broad φ σ _ a vl l,in_broad φ σ _ b vr r⟩,?_⟩
  unfold Twin.matrix Twin.hard decodePair
  unfold pairedTape at a b
  simp only [G,a,b]
  exact bound y c

#print axioms packing
end Response.Regular.PairingLimit.Planted
