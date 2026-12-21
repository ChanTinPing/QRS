module

public import Response.Regular.SelfVariance
public import Response.Regular.TwinSites
@[expose] public section

open Finset Equiv Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {E V C : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {n : ℕ}

def wilds (x : StarTape V C (n+1)) :=
  univ.filter fun i => tapePort x i = (none,none)

def pairs (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V C (n+1)) :=
  univ.filter fun σ => pairedTape φ σ x

def mates (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) :=
  (groupedNet φ σ).rev

def self (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V C (n+1)) :
    SelfClass (wilds x) (pairs φ x) (mates φ) where
  turn σ _ := (groupedNet φ σ).turn
  free σ _ i _ := Twin.turns φ σ i
  stays σ h i a := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mates,(tape_reverse φ σ x).mp (mem_filter.mp h).2 i,(mem_filter.mp a).2]
    rfl
  sw a b σ := switchSlots φ a b * σ
  twice a _ b _ := by
    intro σ
    exact Equiv.ext fun z => by
      simp only [Equiv.Perm.mul_apply,switchSlots,Equiv.trans_apply,Equiv.apply_symm_apply,
        Equiv.swap_apply_self,Equiv.symm_apply_apply]
  into a ha b hb σ h := mem_filter.mpr ⟨mem_univ _,switching_preserves (mem_filter.mp h).2
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)⟩
  action a _ b _ σ _ := switched φ σ a b

def shared (x : StarTape V C (n+1)) (i j : V × Fin (n+1)) : ℝ :=
  if ∃ c, c ∈ Twin.menu (x i.1) ∧ c ∈ Twin.menu (x j.1) then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem shared_range (x : StarTape V C (n+1)) (i j) :
    shared x i j ∈ Set.Icc (0:ℝ) 1 := by unfold shared; split <;> norm_num

end Response.Regular.Residual
