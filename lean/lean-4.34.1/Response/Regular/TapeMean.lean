module

public import Response.Regular.PlantedExpansion
@[expose] public section

open Finset Real Equiv Filter Topology Response.ER
open scoped Classical
noncomputable section
namespace Response.Regular
variable {E V C : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype C] [LinearOrder C] {d : ℕ}

def messageFamily (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))
    (σ : Perm (E × Bool)) :=
  univ.filter fun m : V × Fin (d+1) → Option C =>
    inTape (groupedNet φ σ) m ∈ A ∧ ∃ h, (groupedNet φ σ).Valid m h

def testedMean (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))
    (P : Perm (E × Bool) → (V × Fin (d+1) → Option C) → (V → Option C) → Prop) :=
  (∑ σ, (((messageFamily φ A σ).filter fun m =>
    P σ m (centreTape (inTape (groupedNet φ σ) m))).card:ℝ)) / Fintype.card (Perm (E × Bool))

theorem tape_mean (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))
    (ok : ∀ x ∈ A, viable x)
    (P : Perm (E × Bool) → (V × Fin (d+1) → Option C) → (V → Option C) → Prop)
    (p : ℝ) :
    eventWeight (outcomes φ A) (fun _ => plantingMass E V C (d+1) p)
      (fun ω => P ω.1 (tapeOut ω) (tapeCentre ω)) =
    q p (Fintype.card C)^Fintype.card E * testedMean φ A P /
      Z p (Fintype.card C) (d+1)^Fintype.card V := by
  let Y := fun σ => (messageFamily φ A σ).filter fun m =>
    P σ m (centreTape (inTape (groupedNet φ σ) m))
  let X := (outcomes φ A).filter fun ω => P ω.1 (tapeOut ω) (tapeCentre ω)
  have count : X.card = ∑ σ, (Y σ).card := by
    rw [← card_sigma]
    refine card_bij (fun ω _ => ⟨ω.1,tapeOut ω⟩) ?_ ?_ ?_
    · intro ω hω
      obtain ⟨m,h⟩ := mem_filter.mp hω
      obtain ⟨z,e⟩ := (mem_filter.mp m).2
      have g : inTape (groupedNet φ ω.1) (tapeOut ω) = ω.2 := e
      refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,g.symm ▸ z,_,paired_valid φ ω.1 ω.2 (ok _ z) e⟩,?_⟩⟩
      change P ω.1 (tapeOut ω) (centreTape (inTape (groupedNet φ ω.1) (tapeOut ω)))
      rw [g]
      exact h
    · rintro ⟨σ,x⟩ hx ⟨τ,y⟩ hy he
      obtain ⟨g,j⟩ := Sigma.mk.inj he
      change σ = τ at g
      subst τ
      have e : outTape x = outTape y := eq_of_heq j
      have a : inTape (groupedNet φ σ) (outTape x) = x := (mem_filter.mp (mem_filter.mp hx).1).2.2
      have b : inTape (groupedNet φ σ) (outTape y) = y := (mem_filter.mp (mem_filter.mp hy).1).2.2
      rw [e,b] at a
      rw [a]
    · rintro ⟨σ,m⟩ hm
      obtain ⟨z,test⟩ := mem_filter.mp (mem_sigma.mp hm).2
      obtain ⟨a,h,v⟩ := (mem_filter.mp z).2
      obtain ⟨x,_,pair,e,_⟩ := valid_paired φ σ v
      change m = outTape x at e
      subst m
      change inTape (groupedNet φ σ) (outTape x) = x at pair
      rw [pair] at a test
      exact ⟨(σ,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,pair⟩,test⟩,rfl⟩
  unfold eventWeight
  rw [← sum_filter,sum_const,nsmul_eq_mul,count,Nat.cast_sum]
  unfold plantingMass testedMean Y
  ring

end Response.Regular
