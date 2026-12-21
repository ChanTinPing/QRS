module

public import Response.Regular.ValidTape
public import Response.Regular.WarningRatio
@[expose] public section

open Finset Equiv Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {E V C : Type} {d : ℕ} [Fintype C] [DecidableEq C]

def groupedNet (φ : E × Bool ≃ V × Fin d) (σ : Perm (E × Bool)) : Net (V × Fin d) V where
  src := Prod.fst
  rev w := let z := σ.symm (φ.symm w); φ (σ (z.1,!z.2))
  turn := by intro w; simp

theorem grouped_turn (φ : E × Bool ≃ V × Fin d) (σ : Perm (E × Bool)) (i : E) (b : Bool) :
    (groupedNet φ σ).rev (φ (σ (i,b))) = φ (σ (i,!b)) := by simp [groupedNet]

def tapePort (x : StarTape V C (d+1)) (w : V × Fin (d+1)) :=
  (x w.1 w.2,outTape x w)

def pairedTape (φ : E × Bool ≃ V × Fin (d+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (d+1)) := inTape (groupedNet φ σ) (outTape x) = x

theorem tape_reverse (φ : E × Bool ≃ V × Fin (d+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (d+1)) :
    pairedTape φ σ x ↔
      ∀ w, tapePort x ((groupedNet φ σ).rev w) = (tapePort x w).swap := by
  have aux : pairedTape φ σ x ↔
      ∀ w, outTape x ((groupedNet φ σ).rev w) = x w.1 w.2 := by
    exact ⟨fun h w => congrFun (congrFun h w.1) w.2,fun h => funext fun v => funext fun i => h (v,i)⟩
  rw [aux]
  refine ⟨fun h w => Prod.ext ?_ (h w),fun h w => congrArg Prod.snd (h w)⟩
  have t := h ((groupedNet φ σ).rev w)
  rw [(groupedNet φ σ).turn] at t
  exact t.symm

theorem tape_compatible [Fintype E] (φ : E × Bool ≃ V × Fin (d+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (d+1)) :
    compatible Prod.swap (tapePort x ∘ φ ∘ σ) = if pairedTape φ σ x then 1 else 0 := by
  rw [indicator]
  refine if_congr ?_ rfl rfl
  rw [tape_reverse]
  constructor
  · intro h w
    obtain ⟨p,rfl⟩ := φ.surjective w
    obtain ⟨⟨i,b⟩,rfl⟩ := σ.surjective p
    rw [grouped_turn]
    cases b
    · exact (h i).symm
    · exact (congrArg Prod.swap (h i)).symm.trans (Prod.swap_swap _)
        |>.symm
  · intro h i
    have e := h (φ (σ (i,false)))
    rw [grouped_turn] at e
    exact e.symm

theorem paired_valid (φ : E × Bool ≃ V × Fin (d+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (d+1)) (ok : viable x) (pair : pairedTape φ σ x) :
    (groupedNet φ σ).Valid (outTape x) (centreTape x) := by
  rw [valid_tape _ rfl]
  unfold pairedTape at pair
  rw [pair]
  exact ⟨ok,rfl,rfl⟩

theorem valid_paired (φ : E × Bool ≃ V × Fin (d+1)) (σ : Perm (E × Bool))
    {m : V × Fin (d+1) → Option C} {h : V → Option C}
    (g : (groupedNet φ σ).Valid m h) :
    ∃ x, viable x ∧ pairedTape φ σ x ∧ m = outTape x ∧ h = centreTape x := by
  obtain ⟨ok,e,l⟩ := (valid_tape _ rfl m h).mp g
  exact ⟨_,ok,by unfold pairedTape; rw [← e],e,l⟩

end Response.Regular
