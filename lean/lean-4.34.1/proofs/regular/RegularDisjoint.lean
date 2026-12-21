module

public import RegularDecodeTapes
@[expose] public section

/-! A finite packing inequality for the low-overlap pairs of retained
messages and the rejected portion of the two-copy window. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

open Equiv
variable {k d m n : ℕ} (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1))
    (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b)) (σ : Perm (Fin m × Bool))
    (tilt : ℕ → (Star k (d+1) → ℕ) → ℝ)
    (tilt₂ : ℕ → (Star k (d+1) × Star k (d+1) → ℕ) → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop)

def survivors (σ : Config (d+1) n) :=
  (retained τ Prod.swap portPair tilt (menuRule k (d+1)) good σ).image outTape

def missing (σ : Config (d+1) n) :=
  rejected τ replicaRev replicaPort tilt₂ (eitherRule (menuRule k (d+1))) (fun _ _ => True) σ

def decodePair (y : Fin n → Star k (d+1) × Star k (d+1)) :=
  (outTape (Prod.fst ∘ y), outTape (Prod.snd ∘ y))

include hτ in
theorem survivors_card :
    (survivors τ tilt good (φ.permCongr σ)).card =
    (retained τ Prod.swap portPair tilt (menuRule k (d+1)) good (φ.permCongr σ)).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  exact (tape_retained τ φ hτ σ tilt good x hx).1.symm.trans
    ((congrArg (inTape (groupedNet φ σ)) e).trans (tape_retained τ φ hτ σ tilt good y hy).1)

include hτ in
theorem missing_inj : Set.InjOn (decodePair (n:=n) (k:=k) (d:=d)) (↑(missing τ tilt₂ (φ.permCongr σ))) := by
  intro x hx y hy e
  obtain ⟨a,b,_⟩ := tape_double τ φ hτ σ tilt₂ x (mem_filter.mp hx).2.1
  obtain ⟨c,f,_⟩ := tape_double τ φ hτ σ tilt₂ y (mem_filter.mp hy).2.1
  have l := a.symm.trans ((congrArg (inTape (groupedNet φ σ)) (congrArg Prod.fst e)).trans c)
  have r := b.symm.trans ((congrArg (inTape (groupedNet φ σ)) (congrArg Prod.snd e)).trans f)
  exact funext fun i => Prod.ext (congrFun l i) (congrFun r i)

private theorem accepted {W A : Type} [Fintype W] [DecidableEq W] (rev : A → A)
    (port : W → Fin (d+1) → A) (f : ℕ → (W → ℕ) → ℝ)
    (b : BanRule (d+1) W) (p : (i : ℕ) → Sample W i (d+1) → Prop)
    (y : Fin n → W) (s : Config (d+1) n)
    (h : 0 < density (τ n) rev port (f n) (y,s)) (hp : p n (y,s))
    (clear : ∀ i, violations τ b n (y,s) i = 0) : y ∈ retained τ rev port f b p s :=
  mem_filter.mpr ⟨mem_univ _,h,hp,clear⟩

include hτ in
theorem disjoint_pair {y : Fin n → Star k (d+1) × Star k (d+1)}
    (hy : y ∈ missing τ tilt₂ (φ.permCongr σ)) :
    let U := survivors τ tilt good (φ.permCongr σ)
    decodePair y ∉ U ×ˢ U := by
  intro U both
  obtain ⟨l,r⟩ := mem_product.mp both
  obtain ⟨a,ha,ea⟩ := mem_image.mp l
  obtain ⟨b,hb,eb⟩ := mem_image.mp r
  obtain ⟨pos,neg⟩ := (mem_filter.mp hy).2
  obtain ⟨left,right,_⟩ := tape_double τ φ hτ σ tilt₂ y pos
  have pa := (tape_retained τ φ hτ σ tilt good a ha).1
  have pb := (tape_retained τ φ hτ σ tilt good b hb).1
  have le : a = Prod.fst ∘ y := pa.symm.trans ((congrArg (inTape (groupedNet φ σ)) ea).trans left)
  have re : b = Prod.snd ∘ y := pb.symm.trans ((congrArg (inTape (groupedNet φ σ)) eb).trans right)
  subst a b
  exact neg (accepted τ _ _ _ _ _ _ _ pos trivial (clear_double τ _ _ _
    (mem_filter.mp ha).2.2.2 (mem_filter.mp hb).2.2.2))

#print axioms disjoint_pair
end Response.Regular.PairingLimit.Planted
