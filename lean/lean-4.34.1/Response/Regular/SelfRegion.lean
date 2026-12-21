module

public import Response.Regular.SelfPin
public import Response.ER.Fibre
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V : Type} [DecidableEq W] [Fintype V] (src : W → V) (R : W → W → Prop)
    (U : Finset W) (q : W → W)

def region (x : V) := univ.filter fun y =>
  ∀ P : V → Prop, P x → (∀ i ∈ U, R i (q i) → P (src i) → P (src (q i))) → P y

omit [DecidableEq W] in
theorem origin (x : V) : x ∈ region src R U q x :=
  mem_filter.mpr ⟨mem_univ _,fun _ hx _ => hx⟩

omit [DecidableEq W] in
theorem hop {x : V} {i : W} (hi : i ∈ U) (active : R i (q i))
    (h : src i ∈ region src R U q x) : src (q i) ∈ region src R U q x :=
  mem_filter.mpr ⟨mem_univ _,fun P hx c => c i hi active ((mem_filter.mp h).2 P hx c)⟩

theorem region_sub {x y : V} (h : y ∈ region src R U q x) :
    region src R U q y ⊆ region src R U q x := by
  intro z hz
  exact (mem_filter.mp hz).2 _ h (fun i hi a => hop src R U q hi a)

def sockets (src : W → V) (U : Finset W) (x : V) := U.filter fun i => src i = x

def branch (i : W) :=
  if R i (q i) then region src R (rest U i (q i)) q (src (q i)) else ∅

theorem cover (turn : Function.Involutive q) (x : V) :
    region src R U q x ⊆ insert x ((sockets src U x).biUnion (branch src R U q)) := by
  intro y hy
  refine (mem_filter.mp hy).2 (fun z => z ∈ insert x
    ((sockets src U x).biUnion (branch src R U q))) (mem_insert_self _ _) ?_
  intro i hi a h
  by_cases e : src i = x
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩,by
      rw [branch,ite_eq_left a]
      exact origin _ _ _ _ _⟩)
  obtain ⟨j,hj,b⟩ := mem_biUnion.mp ((mem_insert.mp h).resolve_left e)
  by_cases t : i = q j
  · rw [t,turn j,(mem_filter.mp hj).2]
    exact mem_insert_self _ _
  have s : i ≠ j := fun r => e (r.symm ▸ (mem_filter.mp hj).2)
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,?_⟩)
  unfold branch at b ⊢
  split at b
  next r =>
    rw [ite_eq_left r]
    exact hop _ _ _ _ (mem_erase.mpr ⟨t,mem_erase.mpr ⟨s,hi⟩⟩) a b
  next => simp at b

theorem size (turn : Function.Involutive q) (x : V) :
    ((region src R U q x).card:ℝ) ≤
      1 + ∑ i ∈ sockets src U x, ((branch src R U q i).card:ℝ) := by
  have t := (card_le_card (cover src R U q turn x)).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
  rw [add_comm]
  exact_mod_cast t

end Response.Regular.SelfClass
