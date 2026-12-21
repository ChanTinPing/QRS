module

public import Response.Regular.ResidualClass
@[expose] public section

open Finset Equiv Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {E V C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {n : ℕ}
    {φ : E × Bool ≃ V × Fin (n+1)} {σ : Perm (E × Bool)} {x : StarTape V C (n+1)}

omit [DecidableEq V] in
theorem wild_residual (ok : viable x) (pair : pairedTape φ σ x) {i}
    (h : (groupedNet φ σ).residual (outTape x) i) : i ∈ wilds x := by
  obtain ⟨_,u,v⟩ := h
  have H := paired_valid φ σ x ok pair
  obtain ⟨a,b⟩ := H.shared u v
  have z : outTape x ((groupedNet φ σ).rev i) = none := H.silent b
  refine mem_filter.mpr ⟨mem_univ _,Prod.ext ?_ (H.silent a)⟩
  exact (congrFun (congrFun pair i.1) i.2).symm.trans z

omit [DecidableEq V] [Fintype V] in
theorem shared_eq (pair : pairedTape φ σ x) (i) :
    shared x i (mates φ σ i) =
      if (groupedNet φ σ).residual (outTape x) i then 1 else 0 := by
  have eq (v c) : (groupedNet φ σ).allowed (outTape x) v c ↔ c ∈ Twin.menu (x v) := by
    unfold pairedTape at pair
    rw [tape_allowed _ rfl,pair]
    simp [Twin.menu]
  unfold shared
  refine if_congr ?_ rfl rfl
  simp only [Net.residual,eq]
  rfl

def active (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (n+1)) :=
  univ.filter fun i => (groupedNet φ σ).residual (outTape x) i

omit [DecidableEq V] in
theorem score_eq (ok : viable x) (pair : pairedTape φ σ x) :
    SelfClass.score (wilds x) (shared x) (mates φ σ) = (active φ σ x).card := by
  have eq : (wilds x).filter ((groupedNet φ σ).residual (outTape x)) = active φ σ x := by
    ext i
    simp only [active,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    exact wild_residual ok pair
  simp only [SelfClass.score,shared_eq pair,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

end Response.Regular.Residual
