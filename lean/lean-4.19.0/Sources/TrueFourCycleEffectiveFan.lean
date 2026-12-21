module

public import TrueFourCycleOwnedBraceTransfer
@[expose] public section

/-! A clean open effective core is a fan over an ordinary link path,
with the initial planted triangle's rim edge still present but its
triangle disabled. Rim length at least four is essential. -/
namespace JSP960.TrueFourCycle
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def fanForward {L : ℕ} (i j : Fin L) : Prop := i.val+1 = j.val

def fanRim {L : ℕ} (i j : Fin L) : Prop :=
  fanForward i j ∨ fanForward j i ∨
    (i.val = 0 ∧ j.val+1 = L) ∨ (j.val = 0 ∧ i.val+1 = L)

theorem fanRim_no_triangle {L : ℕ} (hL : 4 ≤ L) (i j k : Fin L)
    (hij : fanRim i j) (hjk : fanRim j k) (hki : fanRim k i) : False := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  unfold fanRim fanForward at *
  rcases hij with h|h|h|h <;> rcases hjk with h'|h'|h'|h' <;>
    rcases hki with h''|h''|h''|h'' <;> omega

abbrev FanVertex (L : ℕ) := Unit ⊕ Fin L

def openFanAdj {L : ℕ} : FanVertex L → FanVertex L → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr i, .inr j => fanRim i j

def plantedFanSeed {L : ℕ} (a b c : FanVertex L) : Prop :=
  match a,b,c with
  | .inl _,.inr i,.inr j | .inr i,.inl _,.inr j | .inr i,.inr j,.inl _ =>
      (i.val = 0 ∧ j.val+1 = L) ∨ (j.val = 0 ∧ i.val+1 = L)
  | _,_,_ => False

def openFanTriangle {L : ℕ} (a b c : FanVertex L) : Prop :=
  openFanAdj a b ∧ openFanAdj b c ∧ openFanAdj c a ∧ ¬ plantedFanSeed a b c

theorem openFanTriangle_rim_arm {L : ℕ} (hL : 4 ≤ L)
    {a b c : FanVertex L} (h : openFanTriangle a b c) :
    ∃ i j : Fin L, (fanForward i j ∨ fanForward j i) ∧
      ({a,b,c} : Finset (FanVertex L)) = {.inl (),.inr i,.inr j} := by
  cases a <;> cases b <;> cases c <;>
    simp only [openFanTriangle,openFanAdj,plantedFanSeed,false_and,and_false,true_and,
      and_true] at h
  · rename_i x i j
    cases x
    obtain ⟨hR,hN⟩ := h
    refine ⟨i,j,?_,rfl⟩
    rcases hR with hF | hF | hS | hS
    · exact Or.inl hF
    · exact Or.inr hF
    · exact (hN (Or.inl hS)).elim
    · exact (hN (Or.inr hS)).elim
  · rename_i i x j
    cases x
    obtain ⟨hR,hN⟩ := h
    refine ⟨i,j,?_,?_⟩
    · rcases hR with hF | hF | hS | hS
      · exact Or.inr hF
      · exact Or.inl hF
      · exact (hN (Or.inr hS)).elim
      · exact (hN (Or.inl hS)).elim
    · ext v
      simp [or_left_comm]
  · rename_i i j x
    cases x
    obtain ⟨hR,hN⟩ := h
    refine ⟨i,j,?_,?_⟩
    · rcases hR with hF | hF | hS | hS
      · exact Or.inl hF
      · exact Or.inr hF
      · exact (hN (Or.inl hS)).elim
      · exact (hN (Or.inr hS)).elim
    · ext v
      simp [or_assoc,or_left_comm,or_comm]
  · exact (fanRim_no_triangle hL _ _ _ h.1 h.2.1 h.2.2.1).elim

theorem openFan_spoke_row_card {L : ℕ} (i : Fin L) :
    (Finset.univ.filter fun x : FanVertex L => openFanTriangle (.inl ()) (.inr i) x).card ≤ 2 := by
  classical
  let C := Finset.univ.filter fun x : FanVertex L => openFanTriangle (.inl ()) (.inr i) x
  have select (x : FanVertex L) (hx : x ∈ C) :
      ∃ j : Fin L, x = .inr j ∧ (fanForward i j ∨ fanForward j i) := by
    have hh : openFanTriangle (.inl ()) (.inr i) x := (Finset.mem_filter.mp hx).2
    cases x with
    | inl z => simp [openFanTriangle,openFanAdj] at hh
    | inr j =>
      refine ⟨j,rfl,?_⟩
      rcases hh.2.1 with hF | hF | hS | hS
      · exact Or.inl hF
      · exact Or.inr hF
      · exact (hh.2.2.2 (Or.inl hS)).elim
      · exact (hh.2.2.2 (Or.inr hS)).elim
  apply (Finset.card_le_card_of_injOn (s:=C) (t:=(Finset.univ : Finset (Fin 2)))
    (fun x => if ∃ j : Fin L, x = .inr j ∧ fanForward i j then 0 else 1) ?_ ?_).trans
  · simp
  · intro x hx
    exact Finset.mem_univ _
  · intro x hx y hy hEq
    obtain ⟨j,rfl,hj⟩ := select x hx
    obtain ⟨k,rfl,hk⟩ := select y hy
    have hJ : (∃ a : Fin L, (.inr j : FanVertex L) = .inr a ∧ fanForward i a) ↔ fanForward i j := by
      simp
    have hK : (∃ a : Fin L, (.inr k : FanVertex L) = .inr a ∧ fanForward i a) ↔ fanForward i k := by
      simp
    simp only [hJ,hK] at hEq
    have hv : j.val = k.val := by
      unfold fanForward at *
      rcases hj with hj|hj <;> rcases hk with hk|hk
      · omega
      · rw [if_pos hj,if_neg (show i.val+1 ≠ k.val by omega)] at hEq
        exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hEq)
      · rw [if_neg (show i.val+1 ≠ j.val by omega),if_pos hk] at hEq
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hEq)
      · omega
    exact congrArg Sum.inr (Fin.ext hv)

end
end JSP960.TrueFourCycle

