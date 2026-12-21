module

public import RegularShortPins
public import RegularSupport
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

/-! Counting short socket prescriptions that avoid a set of vertices. -/

noncomputable section
namespace Response.Regular.PairingLimit
open Finset
open scoped Classical

private def increasing {α : Type} [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun z => z.1 < z.2

private theorem mem_increasing {α : Type} [LinearOrder α] {s : Finset α} {x : α × α} :
    x ∈ increasing s ↔ x.1 ∈ s ∧ x.2 ∈ s ∧ x.1 < x.2 := by
  simp only [increasing, mem_filter, mem_product, and_assoc]

private theorem increasing_card {α : Type} [LinearOrder α] (s : Finset α) :
    ((increasing s).card : ℝ) = s.card * ((s.card : ℝ)-1) / 2 := by
  rw [increasing, card_product_filter_lt, Nat.cast_choose_two]

private theorem offDiag_card_real (d : ℕ) :
    (((univ : Finset (Fin d)).offDiag).card : ℝ) = d * ((d : ℝ)-1) := by
  rw [offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

private theorem sorted_pair_unique {α β : Type} [DecidableEq α] [LinearOrder β]
    (f : α → β) {a b c e : α} (hab : f a < f b) (hce : f c < f e)
    (h : ({a, b} : Finset α) = {c, e}) : a = c ∧ b = e := by
  have ha : a ∈ ({c, e} : Finset α) := h ▸ mem_insert_self _ _
  have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_self _ _
  have ha' : a = c := by
    rcases mem_insert.mp ha with hac|hae
    · exact hac
    · have h' := mem_singleton.mp hae
      have hca : c ≠ a := fun e => hce.ne (congrArg f (e.trans h'))
      have hcb : c = b := by simpa only [mem_insert, mem_singleton, hca, false_or] using hc
      exact (hce.not_gt (by simpa only [h', ← hcb] using hab)).elim
  have hb : b ∈ ({c, e} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  have hbc : b ≠ c := fun h' => hab.ne (congrArg f (ha'.trans h'.symm))
  exact ⟨ha', by simpa only [mem_insert, mem_singleton, hbc, false_or] using hb⟩

section FixedSize
variable {n d : ℕ}

private theorem avoids_loop (s : Finset (Fin n)) (v : Fin n) (a b : Fin d) :
    Disjoint (vertices ({((v, a), (v, b))} : Pins (socket n d))) s ↔ v ∉ s := by
  simp [vertices]

private theorem avoids_double (s : Finset (Fin n)) (v w : Fin n) (a b c e : Fin d) :
    Disjoint (vertices ({((v, a), (w, c)), ((v, b), (w, e))} : Pins (socket n d))) s ↔
      v ∉ s ∧ w ∉ s := by
  simp [vertices, disjoint_insert_left]

private theorem loop_avoiding (s : Finset (Fin n)) :
    (((shortPins n d 0).filter fun P => Disjoint (vertices P) s).card : ℝ) =
      (n-s.card : ℕ) * (d * ((d : ℝ)-1) / 2) := by
  let g (z : Fin n × (Fin d × Fin d)) : Pins (socket n d) :=
    {((z.1, z.2.1), (z.1, z.2.2))}
  have hcard : (sᶜ ×ˢ increasing (univ : Finset (Fin d))).card =
      ((shortPins n d 0).filter fun P => Disjoint (vertices P) s).card := by
    refine card_bij (fun z _ => g z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hv, ha⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_shortPins_zero.mpr ⟨z.1, z.2.1, z.2.2, (mem_increasing.mp ha).2.2, rfl⟩,
        (avoids_loop s _ _ _).mpr (mem_compl.mp hv)⟩
    · intro z _ y _ h
      have h' := singleton_inj.mp h
      exact Prod.ext (congrArg (fun e => e.1.1) h')
        (Prod.ext (congrArg (fun e => e.1.2) h') (congrArg (fun e => e.2.2) h'))
    · intro P hP
      obtain ⟨hm, ha⟩ := mem_filter.mp hP
      obtain ⟨v, a, b, hab, rfl⟩ := mem_shortPins_zero.mp hm
      exact ⟨(v, a, b), mem_product.mpr ⟨mem_compl.mpr ((avoids_loop s _ _ _).mp ha),
        mem_increasing.mpr ⟨mem_univ _, mem_univ _, hab⟩⟩, rfl⟩
  rw [← hcard, card_product, card_compl, Fintype.card_fin, Nat.cast_mul, increasing_card, card_univ,
    Fintype.card_fin]

private theorem double_avoiding (s : Finset (Fin n)) :
    (((shortPins n d 1).filter fun P => Disjoint (vertices P) s).card : ℝ) =
      fresh 2 (n-s.card) * ((d : ℝ) * ((d : ℝ)-1))^2 / 4 := by
  let g (z : (Fin n × Fin n) × (Fin d × Fin d) × (Fin d × Fin d)) : Pins (socket n d) :=
    {((z.1.1, z.2.1.1), (z.1.2, z.2.2.1)), ((z.1.1, z.2.1.2), (z.1.2, z.2.2.2))}
  have hcard : (increasing sᶜ ×ˢ (increasing (univ : Finset (Fin d)) ×ˢ
      (univ : Finset (Fin d)).offDiag)).card =
      ((shortPins n d 1).filter fun P => Disjoint (vertices P) s).card := by
    refine card_bij (fun z _ => g z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hv, hw, hvw⟩ := mem_increasing.mp (mem_product.mp hz).1
      obtain ⟨hab, hce⟩ := mem_product.mp (mem_product.mp hz).2
      exact mem_filter.mpr ⟨mem_shortPins_one.mpr
        ⟨z.1.1, z.1.2, z.2.1.1, z.2.1.2, z.2.2.1, z.2.2.2, hvw,
          (mem_increasing.mp hab).2.2, (mem_offDiag.mp hce).2.2, rfl⟩,
        (avoids_double s _ _ _ _ _ _).mpr ⟨mem_compl.mp hv, mem_compl.mp hw⟩⟩
    · intro z hz y hy h
      have hz' := (mem_increasing.mp (mem_product.mp (mem_product.mp hz).2).1).2.2
      have hy' := (mem_increasing.mp (mem_product.mp (mem_product.mp hy).2).1).2.2
      obtain ⟨h₁, h₂⟩ := sorted_pair_unique
        (fun p : socket n d × socket n d => p.1.2) hz' hy' h
      exact Prod.ext (Prod.ext (congrArg (fun p => p.1.1) h₁) (congrArg (fun p => p.2.1) h₁))
        (Prod.ext (Prod.ext (congrArg (fun p => p.1.2) h₁) (congrArg (fun p => p.1.2) h₂))
          (Prod.ext (congrArg (fun p => p.2.2) h₁) (congrArg (fun p => p.2.2) h₂)))
    · intro P hP
      obtain ⟨hm, ha⟩ := mem_filter.mp hP
      obtain ⟨v, w, a, b, c, e, hvw, hab, hce, rfl⟩ := mem_shortPins_one.mp hm
      obtain ⟨hv, hw⟩ := (avoids_double s _ _ _ _ _ _).mp ha
      exact ⟨((v, w), (a, b), (c, e)), mem_product.mpr
        ⟨mem_increasing.mpr ⟨mem_compl.mpr hv, mem_compl.mpr hw, hvw⟩,
          mem_product.mpr ⟨mem_increasing.mpr ⟨mem_univ _, mem_univ _, hab⟩,
            mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hce⟩⟩⟩, rfl⟩
  rw [← hcard, card_product, card_product, Nat.cast_mul, Nat.cast_mul, increasing_card, increasing_card,
    offDiag_card_real, card_compl]
  simp only [card_univ, Fintype.card_fin]
  norm_num [fresh, prod_range_succ]
  ring

/-- The exact number of short prescriptions on the unused vertices. -/
theorem short_avoiding (i : Fin 2) (s : Finset (Fin n)) :
    (((shortPins n d i).filter fun P => Disjoint (vertices P) s).card : ℝ) =
      fresh (i.val+1) (n-s.card) * ((d : ℝ)^(i.val+1) * cycleRate ((d : ℝ)-1) i.val) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [loop_avoiding]
    norm_num [fresh, cycleRate, prod_range_succ, mul_div_assoc]
  · rw [double_avoiding]
    norm_num [cycleRate]
    ring

end FixedSize
end Response.Regular.PairingLimit
