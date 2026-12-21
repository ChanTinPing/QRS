module

public import RegularShortPins
public import RegularExcess
@[expose] public section

/-! A loop and a parallel-edge pair are circuits on their actual socket prescriptions. -/

noncomputable section
namespace Response.Regular.PairingLimit
open Finset
open scoped Classical

variable {n d : ℕ}

private theorem loop_circuit (v : Fin n) (a b : Fin d) (hab : a < b) :
    Circuit ({((v, a), (v, b))} : Pins (socket n d)) := by
  refine ⟨by simp [vertices], ?_, ?_⟩
  · intro Q hQ hn
    rw [eq_empty_of_ssubset_singleton hQ] at hn
    exact (not_nonempty_empty hn).elim
  · simp [endpoints, hab.ne]

private theorem double_circuit (v w : Fin n) (a b c e : Fin d)
    (hvw : v < w) (hab : a < b) (hce : c ≠ e) :
    Circuit ({((v, a), (w, c)), ((v, b), (w, e))} : Pins (socket n d)) := by
  let x : socket n d × socket n d := ((v, a), (w, c))
  let y : socket n d × socket n d := ((v, b), (w, e))
  let P : Pins (socket n d) := {x, y}
  have hxy : x ≠ y := fun h => hab.ne (congrArg (fun u => u.1.2) h)
  have hcard : P.card = 2 := card_pair_eq_two_iff.mpr hxy
  change Circuit P
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard]
    simpa [vertices, P, x, y] using (card_pair_eq_two_iff.mpr hvw.ne : ({v, w} : Finset (Fin n)).card = 2)
  · intro Q hQ hn
    have hlt := card_lt_card hQ
    have hpos := card_pos.mpr hn
    obtain ⟨u, rfl⟩ := card_eq_one.mp (show Q.card = 1 by omega)
    have hu : u ∈ P := hQ.1 (mem_singleton_self _)
    simp only [P, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · simp [vertices, x, hvw.ne]
    · simp [vertices, y, hvw.ne]
  · have hn : [x, y].Nodup := by simp [hxy]
    have hp : P.toList.Perm [x, y] :=
      (List.perm_ext_iff_of_nodup P.nodup_toList hn).mpr (by intro u; simp [P])
    have he : (endpoints [x, y]).Nodup := by
      simp [endpoints, x, y, List.nodup_cons, Prod.mk.injEq, hvw.ne, hvw.ne.symm, hab.ne, hce]
    exact (List.Perm.flatMap_right _ hp).nodup_iff.mpr he

/-- Every short prescription is a circuit, with its index plus one edges. -/
theorem short_circuit (i : Fin 2) (P : Pins (socket n d)) (h : P ∈ shortPins n d i) :
    Circuit P ∧ P.card = i.val+1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · obtain ⟨v, a, b, hab, rfl⟩ := mem_shortPins_zero.mp h
    exact ⟨loop_circuit v a b hab, by simp⟩
  · obtain ⟨v, w, a, b, c, e, hvw, hab, hce, rfl⟩ := mem_shortPins_one.mp h
    refine ⟨double_circuit v w a b c e hvw hab hce, ?_⟩
    exact card_pair_eq_two_iff.mpr fun h => hab.ne (congrArg (fun u => u.1.2) h)

end Response.Regular.PairingLimit
