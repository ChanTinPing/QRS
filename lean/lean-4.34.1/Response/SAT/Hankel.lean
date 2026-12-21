module

public import Response.SAT.Jump
public import Response.SAT.Chord
@[expose] public section
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Response.SAT.Reflection
open Disk
variable {ι : Type} [Fintype ι] {H : ℝ → ι → ι → ℝ}

structure Hankel (H : ℝ → ι → ι → ℝ) : Prop where
  symm : ∀ t ∈ unit, ∀ a b, H t a b = H t b a
  psd : ∀ (β : Type) [Fintype β] (t : β → ℝ) (i : β → ι), (∀ j, t j ∈ unit) →
    Positive (fun a b => H ((t a+t b)/2) (i a) (i b))

theorem Hankel.mesh (hh : Hankel H) {n : ℕ} (hn : 0 < n) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (u : Fin m → ι → ℝ), (∀ l, 0 ≤ q l) ∧
      (∀ j : ℕ, j < n → ∀ a b, H ((j:ℝ)/n) a b = ∑ l, (q l)^j * (u l a*u l b)) ∧
      (∀ a, ∑ l, (q l)^n * (u l a*u l a) ≤ H 1 a a) := by
  let t := fun i : Fin (n+1) × ι => (i.1.val:ℝ)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht (i) : t i ∈ unit := by
    refine ⟨by unfold t; positivity, (div_le_one hn').mpr ?_⟩
    exact_mod_cast Nat.lt_succ_iff.mp i.1.isLt
  have hs (i j) : H ((t i+t j)/2) i.2 j.2 = H ((t j+t i)/2) j.2 i.2 := by
    rw [add_comm (t j)]
    exact hh.symm _ ⟨by linarith [(ht i).1,(ht j).1], by linarith [(ht i).2,(ht j).2]⟩ _ _
  obtain ⟨p,v,hv⟩ := vectors hs (hh.psd _ t Prod.snd ht)
  let V := fun (i : ℕ) (a : ι) => v (⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩,a)
  have he (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (a b) :
      ⟪V i a,V j b⟫ = H ((i/(n:ℝ)+j/(n:ℝ))/2) a b := by
    simp only [V,hv,t,min_eq_left hi,min_eq_left hj]
  have hd (j : ℕ) (hj : j ≤ n) (a b) :
      ⟪V j a,V j b⟫ = H (j/(n:ℝ)) a b := by
    rw [he _ _ hj hj,add_self_div_two]
  have hk (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (a b) :
      ⟪V (i+1) a,V j b⟫ = ⟪V i a,V (j+1) b⟫ := by
    rw [he _ _ hi hj.le,he _ _ hi.le hj]
    push_cast
    congr 1
    ring
  obtain ⟨m,q,u,hq,hl,hu⟩ := jump V hk
  refine ⟨m,q,u,hq,fun j hj a b => (hd j hj.le a b).symm.trans (hl j hj a b),?_⟩
  intro a
  simpa only [hd n le_rfl,div_self hn'.ne'] using hu a
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Hankel.mesh
