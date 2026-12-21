module

public import RegularPatterns
@[expose] public section

/-! Socket prescriptions for the two actual short counts. -/

noncomputable section
namespace Response.Regular.PairingLimit
open Finset
open scoped Classical

private abbrev Triple (n d : ℕ) := Fin n × Fin d × Fin d

section FixedSize
variable {n d : ℕ}

private def loopOf (z : Triple n d) : Pins (socket n d) :=
  {((z.1, z.2.1), (z.1, z.2.2))}

private def doubleOf (z y : Triple n d) : Pins (socket n d) :=
  {((z.1, z.2.1), (y.1, y.2.1)), ((z.1, z.2.2), (y.1, y.2.2))}

private def loopFamily (n d : ℕ) : Finset (Pins (socket n d)) :=
  (univ.filter fun z : Triple n d => z.2.1 < z.2.2).image loopOf

private def doubleFamily (n d : ℕ) : Finset (Pins (socket n d)) :=
  (univ.filter fun t : Triple n d × Triple n d =>
    t.1.1 < t.2.1 ∧ t.1.2.1 < t.1.2.2 ∧ t.2.2.1 ≠ t.2.2.2).image fun t => doubleOf t.1 t.2

/-- Candidate prescriptions for a loop or a pair of parallel edges. -/
def shortPins (n d : ℕ) (i : Fin 2) : Finset (Pins (socket n d)) :=
  if i = 0 then loopFamily n d else doubleFamily n d

private theorem mem_loopFamily {P : Pins (socket n d)} :
    P ∈ loopFamily n d ↔ ∃ z : Triple n d, z.2.1 < z.2.2 ∧ loopOf z = P := by
  simp only [loopFamily, mem_image, mem_filter, mem_univ, true_and]

private theorem mem_doubleFamily {P : Pins (socket n d)} :
    P ∈ doubleFamily n d ↔
      ∃ z y : Triple n d, z.1 < y.1 ∧ z.2.1 < z.2.2 ∧ y.2.1 ≠ y.2.2 ∧ doubleOf z y = P := by
  simp only [doubleFamily, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨z, y⟩, ⟨hv, ha, he⟩, rfl⟩
    exact ⟨z, y, hv, ha, he, rfl⟩
  · rintro ⟨z, y, hv, ha, he, rfl⟩
    exact ⟨(z, y), ⟨hv, ha, he⟩, rfl⟩

theorem mem_shortPins_zero {P : Pins (socket n d)} :
    P ∈ shortPins n d 0 ↔
      ∃ (v : Fin n) (a b : Fin d), a < b ∧ {((v, a), (v, b))} = P := by
  simp only [shortPins, ite_true, mem_loopFamily, loopOf, Prod.exists]

theorem mem_shortPins_one {P : Pins (socket n d)} :
    P ∈ shortPins n d 1 ↔
      ∃ (v w : Fin n) (a b c e : Fin d), v < w ∧ a < b ∧ c ≠ e ∧
        {((v, a), (w, c)), ((v, b), (w, e))} = P := by
  rw [shortPins, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), mem_doubleFamily]
  constructor
  · rintro ⟨⟨v, a, b⟩, ⟨w, c, e⟩, hv, ha, he, h⟩
    exact ⟨v, w, a, b, c, e, hv, ha, he, h⟩
  · rintro ⟨v, w, a, b, c, e, hv, ha, he, h⟩
    exact ⟨(v, a, b), (w, c, e), hv, ha, he, h⟩

variable (τ : socket n d → socket n d) (σ : Config d n)

private theorem fits_loopOf (z : Triple n d) :
    fits τ σ (loopOf z) ↔ mate τ σ (z.1, z.2.1) = (z.1, z.2.2) := by
  simp [fits, loopOf]

private theorem fits_doubleOf (z y : Triple n d) :
    fits τ σ (doubleOf z y) ↔
      mate τ σ (z.1, z.2.1) = (y.1, y.2.1) ∧ mate τ σ (z.1, z.2.2) = (y.1, y.2.2) := by
  simp [fits, doubleOf]

private theorem loop_occurrences :
    ((loopFamily n d).filter (fits τ σ)).card = (loopSet (mate τ σ)).card := by
  symm
  let g (a : socket n d) : Pins (socket n d) := {(a, mate τ σ a)}
  refine card_bij (fun a _ => g a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hv, hs⟩ := (mem_filter.mp ha).2
    have hg : loopOf (a.1, a.2, (mate τ σ a).2) = g a := by
      change {((a.1, a.2), (a.1, (mate τ σ a).2))} = {(a, mate τ σ a)}
      exact congrArg (fun e : socket n d × socket n d => ({e} : Pins (socket n d)))
        (Prod.ext rfl (Prod.ext hv.symm rfl))
    exact mem_filter.mpr ⟨mem_loopFamily.mpr ⟨_, hs, hg⟩, by simp [fits, g]⟩
  · intro a _ b _ he
    have h : (a, mate τ σ a) ∈ g b := he ▸ mem_singleton_self _
    exact congrArg Prod.fst (mem_singleton.mp h)
  · intro P hP
    obtain ⟨hmem, hfit⟩ := mem_filter.mp hP
    obtain ⟨z, hz, rfl⟩ := mem_loopFamily.mp hmem
    have h := (fits_loopOf τ σ z).mp hfit
    refine ⟨(z.1, z.2.1), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [h]
      exact ⟨rfl, hz⟩
    · simp only [g, h, loopOf]

private theorem sorted_pair_eq {a b c e : Fin d} (hab : a < b) (hce : c < e)
    (h : ({a, b} : Finset (Fin d)) = {c, e}) : a = c ∧ b = e := by
  have ha : a ∈ ({c, e} : Finset (Fin d)) := h ▸ mem_insert_self _ _
  have hb : b ∈ ({c, e} : Finset (Fin d)) := h ▸ mem_insert_of_mem (mem_singleton_self b)
  have hc : c ∈ ({a, b} : Finset (Fin d)) := h.symm ▸ mem_insert_self _ _
  have he : e ∈ ({a, b} : Finset (Fin d)) := h.symm ▸ mem_insert_of_mem (mem_singleton_self e)
  simp only [mem_insert, mem_singleton] at ha hb hc he
  omega

private theorem double_occurrences (hi : Function.Involutive τ) :
    ((doubleFamily n d).filter (fits τ σ)).card = (doubleSet (mate τ σ)).card := by
  symm
  let g (z : Triple n d) : Pins (socket n d) :=
    {((z.1, z.2.1), mate τ σ (z.1, z.2.1)), ((z.1, z.2.2), mate τ σ (z.1, z.2.2))}
  refine card_bij (fun z _ => g z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hs, hv, he⟩ := (mem_filter.mp hz).2
    let a := mate τ σ (z.1, z.2.1)
    let b := mate τ σ (z.1, z.2.2)
    let y : Triple n d := (a.1, a.2, b.2)
    have h₁ : mate τ σ (z.1, z.2.1) = (y.1, y.2.1) := rfl
    have h₂ : mate τ σ (z.1, z.2.2) = (y.1, y.2.2) := Prod.ext he.symm rfl
    have hne : a.2 ≠ b.2 := by
      intro h
      have hs' : (z.1, z.2.1) = (z.1, z.2.2) :=
        σ.symm.injective (hi.injective (σ.injective (Prod.ext he h)))
      exact hs.ne (congrArg Prod.snd hs')
    have hg : g z = doubleOf z y := by simp only [g, doubleOf, h₁, h₂]
    rw [hg]
    exact mem_filter.mpr ⟨mem_doubleFamily.mpr ⟨z, y, hv, hs, hne, rfl⟩, (fits_doubleOf τ σ _ _).mpr ⟨h₁, h₂⟩⟩
  · intro z hz z' hz' he
    have hv : z.1 = z'.1 := by
      simpa [g] using congrArg (fun P : Pins (socket n d) => P.image (fun e => e.1.1)) he
    have hp : ({z.2.1, z.2.2} : Finset (Fin d)) = {z'.2.1, z'.2.2} := by
      simpa only [g, image_insert, image_singleton] using
        congrArg (fun P : Pins (socket n d) => P.image (fun e => e.1.2)) he
    obtain ⟨h₁, h₂⟩ := sorted_pair_eq (mem_filter.mp hz).2.1 (mem_filter.mp hz').2.1 hp
    exact Prod.ext hv (Prod.ext h₁ h₂)
  · intro P hP
    obtain ⟨hm, hf⟩ := mem_filter.mp hP
    obtain ⟨z, y, hv, hs, _, rfl⟩ := mem_doubleFamily.mp hm
    obtain ⟨h₁, h₂⟩ := (fits_doubleOf τ σ z y).mp hf
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, hs, by rw [h₁]; exact hv, by rw [h₁, h₂]⟩,
      by simp only [g, doubleOf, h₁, h₂]⟩

theorem short_occurrences (hi : Function.Involutive τ) (i : Fin 2) :
    occurrences τ (shortPins n d) σ i = short (mate τ σ) i := by
  by_cases h : i = 0
  · simpa only [occurrences, shortPins, short, ite_eq_left h] using loop_occurrences τ σ
  · simpa only [occurrences, shortPins, short, ite_eq_right h] using double_occurrences τ σ hi

end FixedSize

/-- Every pin points forward in vertex order, breaking ties by the socket index. -/
theorem short_forward {n d : ℕ} (i : Fin 2) (P : Pins (socket n d))
    (h : P ∈ shortPins n d i) (e : socket n d × socket n d) (he : e ∈ P) :
    e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) := by
  by_cases hi : i = 0
  · rw [shortPins, ite_eq_left hi] at h
    obtain ⟨z, hz, rfl⟩ := mem_loopFamily.mp h
    rw [loopOf, mem_singleton] at he
    subst e
    exact Or.inr ⟨rfl, hz⟩
  · rw [shortPins, ite_eq_right hi] at h
    obtain ⟨z, y, hv, _, _, rfl⟩ := mem_doubleFamily.mp h
    rw [doubleOf, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> exact Or.inl hv

end Response.Regular.PairingLimit
