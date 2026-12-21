module

public import Response.Regular.ForestPairs
public import Response.ER.ExtensionPairs
@[expose] public section

open Finset Real Response.ER Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V I C : Type} [Fintype I] [DecidableEq C]

def slotNet (v : I × Bool → V) : Net (I × Bool) V where
  src := v
  rev i := (i.1,!i.2)
  turn := by intro i; simp

omit [Fintype I] in
theorem slot_ne (v : I × Bool → V) (i) : (slotNet v).rev i ≠ i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [slotNet]

def jointMap (a b : V → C) := fun x => (a x,b x)

def properPairs (v : I × Bool → V) (s : Finset (V → C × C)) :=
  (s.filter (fun a => budget clash 0 (a ∘ v) = 1)).image
    (fun a => (fun x => (a x).1,fun x => (a x).2))

theorem proper_pair_bound (v : I × Bool → V) (s : Finset (V → C × C)) :
    ((properPairs v s).card:ℝ) ≤ ∑ a ∈ s, budget clash 0 (a ∘ v) := by
  unfold properPairs
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  unfold budget
  split <;> norm_num

theorem proper_pair_mem (v : I × Bool → V) (s : Finset (V → C × C)) (a b : V → C)
    (m : jointMap a b ∈ s)
    (ha : ∀ i, a ((slotNet v).src i) ≠ a ((slotNet v).dst i))
    (hb : ∀ i, b ((slotNet v).src i) ≠ b ((slotNet v).dst i)) :
    (a,b) ∈ properPairs v s := by
  refine mem_image.mpr ⟨jointMap a b,mem_filter.mpr ⟨m,?_⟩,rfl⟩
  unfold budget
  refine ite_eq_left ?_
  unfold mistakes
  refine sum_nonpos fun i _ => ?_
  unfold clash
  split
  next h => exact False.elim ((not_or.mpr ⟨ha (i,false),hb (i,false)⟩) h)
  next => exact le_rfl

end Response.Regular
