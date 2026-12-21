module

public import Response.Zigzag.Palm
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Palm
variable {I Ω : Type} [Fintype Ω] {P : Palm I Ω}
  {i : I} {s : Finset I} {d : I → I → ℝ} {f : Finset I → ℝ}

theorem Bound.restrict (h : P.Bound (insert i s) d f) : P.Bound s d f :=
  fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

theorem Bound.add (h : P.Bound (insert i s) d f) (hi : i ∉ s) :
    P.Bound s d (fun A => f (insert i A)) := by
  intro j hj k hk hne ha A hj' hk'
  have hj'' : j ≠ i := fun e => hi (e ▸ hj)
  have hk'' : k ≠ i := fun e => hi (e ▸ hk)
  have hb := h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne ha
    (insert i A) (by simp [hj'',hj']) (by simp [hk'',hk'])
  simpa only [inc,insert_comm j i,insert_comm k i] using hb

theorem Bound.path (h : P.Bound (insert i s) d f) (hi : i ∉ s)
    (A B : Finset I) (ha : A ⊆ s) (hb : B ⊆ s) (hs : Disjoint A B)
    (he : ∀ j ∈ B, P.adj i j) :
    inc f i (B ∪ A) - inc f i A ≤ ∑ j ∈ B, d i j := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j B hj ih =>
    obtain ⟨hj',hb'⟩ := insert_subset_iff.mp hb
    obtain ⟨hn,hs'⟩ := disjoint_insert_right.mp hs
    have hu := ih hb' hs' fun k hk => he k (mem_insert_of_mem hk)
    have hv := h i (mem_insert_self _ _) j (mem_insert_of_mem hj')
      (fun e => hi (e ▸ hj')) (he j (mem_insert_self _ _)) (B ∪ A)
      (fun he' => hi (union_subset hb' ha he')) (by simp [hj,hn])
    rw [insert_union,sum_insert hj]
    linarith

def actual (P : Palm I Ω) (s : Finset I) (f : Finset I → ℝ) :=
  ∑ x, f (s ∩ P.live x)

theorem Bound.step (h : P.Bound (insert i s) d f) (hi : i ∉ s) (x : Ω) :
    inc f i (s ∩ P.live (P.force i x)) - inc f i (s ∩ P.live x) ≤
    ∑ j ∈ s, (if P.moves i j x then (1:ℝ) else 0) * d i j := by
  let B := s.filter fun j => P.moves i j x
  have he : s ∩ P.live (P.force i x) = B ∪ (s ∩ P.live x) := by
    have hi' := P.increasing i x
    ext j
    simp only [B,mem_inter,mem_union,moves]
    grind
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [he]
  apply h.path hi _ B inter_subset_left (filter_subset _ _)
  · rw [disjoint_left]
    exact fun j hj hh => (mem_filter.mp hh).2.2 (mem_inter.mp hj).2
  exact fun j hj => ⟨x,(mem_filter.mp hj).2⟩
end Response.Zigzag.Palm
