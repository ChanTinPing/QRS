module

public import Response.Cube.Kernel
@[expose] public section

noncomputable section
open Finset
namespace Response.Cube
variable {α : Type} [DecidableEq α] {s : Finset α} {P : Law α} {τ : ℝ}

theorem force_bits (h : Bits τ s P) (K : Finset α) (hk : K ⊆ s) :
    ∃ R, Bits τ (s \ K) R ∧
      ∀ F, P (demand K F) = τ^K.card * R (fun x => F (x ∪ K)) := by
  induction h generalizing K with
  | nil =>
    have : K = ∅ := Finset.subset_empty.mp hk
    subst K
    refine ⟨_, by simpa using (Bits.nil (α:=α) (τ:=τ)), ?_⟩
    intro F
    have e : demand ∅ F = F := by funext x; simp [demand]
    have r : (fun x => F (x ∪ ∅)) = F := by funext x; rw [union_empty]
    rw [e,r]
    simp
  | @step s P a ha h ih =>
    have sub : K.erase a ⊆ s := by
      intro b hb
      exact (mem_insert.mp (hk (mem_of_mem_erase hb))).resolve_left (mem_erase.mp hb).1
    obtain ⟨R,hR,e⟩ := ih _ sub
    by_cases ak : a ∈ K
    · have eq : insert a s \ K = s \ K.erase a := by
        ext x
        by_cases hx : x = a
        · simp [hx,ak,ha]
        · simp [hx]
      rw [eq]
      refine ⟨R,hR,?_⟩
      intro F
      have z := law_zero h (demand K F) fun x hx hv => ha (hx (hv.1 ak))
      have y : (fun x => demand K F (insert a x)) =
          demand (K.erase a) (fun x => F (insert a x)) := by
        funext x
        apply propext
        apply and_congr_left'
        constructor
        · intro h b hb
          exact (mem_insert.mp (h (mem_of_mem_erase hb))).resolve_left (mem_erase.mp hb).1
        · intro h b hb
          by_cases he : b = a
          · exact mem_insert.mpr (.inl he)
          · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨he,hb⟩)))
      have j : ∀ x : Finset α, insert a (x ∪ K.erase a) = x ∪ K := by
        intro x
        rw [← union_insert, insert_erase ak]
      simp only [z,y,e,j,mul_zero,zero_add,← mul_assoc,← pow_succ',card_erase_add_one ak]
    · rw [erase_eq_of_notMem ak] at hR e sub
      have eq : insert a s \ K = insert a (s \ K) := by
        ext x
        by_cases hx : x = a
        · simp [hx,ak]
        · simp [hx]
      rw [eq]
      refine ⟨_,Bits.step a (by simp [ha]) hR,?_⟩
      intro F
      have y : (fun x => demand K F (insert a x)) = demand K (fun x => F (insert a x)) := by
        funext x
        apply propext
        apply and_congr_left'
        constructor
        · intro h b hb
          exact (mem_insert.mp (h hb)).resolve_left (fun he => ak (he ▸ hb))
        · intro h
          exact h.trans (subset_insert _ _)
      simp only [y,e,insert_union]
      ring

def shorten (K : Finset α) (C : Finset (Finset α)) := C.image (fun U => U \ K)

theorem residual (K U x : Finset α) : U ⊆ x ∪ K ↔ U \ K ⊆ x := by
  constructor
  · intro h a ha
    exact (mem_union.mp (h (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2
  · intro h a ha
    by_cases hk : a ∈ K
    · exact mem_union.mpr (.inr hk)
    · exact mem_union.mpr (.inl (h (mem_sdiff.mpr ⟨ha,hk⟩)))

theorem shorten_negative (K : Finset α) (C : Finset (Finset α)) :
    (fun x => negative C (x ∪ K)) = negative (shorten K C) := by
  funext x
  apply propext
  constructor
  · intro h V hv
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hv
    exact fun he => h U hu ((residual K U x).mpr he)
  · intro h U hu he
    exact h _ (mem_image_of_mem _ hu) ((residual K U x).mp he)

/-- A transcript records all active labels K and all negative tests C.
Its residual kernel is exactly the product law with K deleted,
conditioned on the shortened tests. The law R works for all future
sets of test labels at this history. -/
theorem posterior (h : Bits τ s P) (K : Finset α) (hk : K ⊆ s)
    (C : Finset (Finset α)) (hp : 0 < P (demand K (negative C))) (ht : 0 < τ) :
    ∃ R, Bits τ (s \ K) R ∧ 0 < R (negative (shorten K C)) ∧
      ∀ W : Finset α, P (demand K (demand W (negative C))) / P (demand K (negative C)) =
        R (demand (W \ K) (negative (shorten K C))) / R (negative (shorten K C)) := by
  obtain ⟨R,hR,e⟩ := force_bits h K hk
  rw [e,shorten_negative] at hp
  have hn : 0 < τ^K.card := by positivity
  refine ⟨R,hR,pos_of_mul_pos_right hp hn.le,?_⟩
  intro W
  have eq : (fun x => demand W (negative C) (x ∪ K)) =
      demand (W \ K) (negative (shorten K C)) := by
    rw [← shorten_negative]
    funext x
    simp only [demand,residual]
  rw [e,e,eq,shorten_negative,mul_div_mul_left _ _ hn.ne']

end Response.Cube
