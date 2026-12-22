module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
@[expose] public section

/-! Once the old seed closure and the anchor are removed, a clean long
cone's rim is a labelled simple path. Its directed indexing is forced
by the first active root, even when the two candidate frames were
obtained from different routings. -/
namespace JSP960.TrueFourCycle

theorem indexed_path_of_same_adjacency
    {A : Type*} {L : ℕ} (x y : Fin (L+1) ↪ A)
    (adj : A → A → Prop)
    (hX : ∀ i j, adj (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (hY : ∀ i : Fin L, adj (y i.castSucc) (y i.succ))
    (hSet : ∀ i, ∃ j, y i=x j)
    (h0 : x 0=y 0) :
    x=y := by
  classical
  let p : Fin (L+1)→Fin (L+1) := fun i=>Classical.choose (hSet i)
  have hP (i : Fin (L+1)) : y i = x (p i) := Classical.choose_spec (hSet i)
  have hInj : Function.Injective p := by
    intro i j hij
    apply y.injective
    rw [hP i,hP j,hij]
  have hPos0 : p 0=0 := x.injective ((hP 0).symm.trans h0.symm)
  have hAdj (i : Fin L) : (p i.castSucc).val+1=(p i.succ).val ∨
      (p i.succ).val+1=(p i.castSucc).val :=
    (hX _ _).mp (by rw [←hP,←hP]; exact hY i)
  have hAll (k : ℕ) : ∀ hk : k<L+1, (p ⟨k,hk⟩).val=k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact congrArg Fin.val hPos0
      | succ k =>
        let i : Fin L := ⟨k,by omega⟩
        have hPrev : (p i.castSucc).val=k := ih k (by omega) (by omega)
        have hA := hAdj i
        rw [hPrev] at hA
        rcases hA with hA|hA
        · exact hA.symm
        · have hK : 0<k := by omega
          have hOlder : (p ⟨k-1,by omega⟩).val=k-1 :=
            ih (k-1) (by omega) (by omega)
          have hEq : p i.succ=p ⟨k-1,by omega⟩ := by
            apply Fin.ext
            omega
          have impossible : k+1=k-1 := congrArg Fin.val (hInj hEq)
          omega
  ext i
  have hp : p i=i := Fin.ext (hAll i.val i.isLt)
  rw [hP,hp]

theorem equal_anchor_of_two_disjoint_gate_pairs
    {A : Type*} (v a b c d w : A)
    (hab : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d)
    (h₁ : w=v∨w=a∨w=b) (h₂ : w=v∨w=c∨w=d) : w=v := by
  rcases h₁ with h|rfl|rfl
  · exact h
  · exact h₂.elim id (fun h=>False.elim (h.elim hab had))
  · exact h₂.elim id (fun h=>False.elim (h.elim hbc hbd))

end JSP960.TrueFourCycle
