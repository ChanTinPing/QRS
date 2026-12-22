module

public import BookPrivateCavitySameMStaticPathEvent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem fin_alternating_colour {k : ℕ} (c : Fin (k+1)→Bool)
    (hc : ∀ i : Fin k,c i.castSucc≠c i.succ) :
    ∀ i,c i=(if i.val%2=0 then c 0 else !(c 0)) := by
  have h : ∀ n : ℕ,∀ hn : n<k+1,
      c ⟨n,hn⟩=(if n%2=0 then c 0 else !(c 0)) := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      let i : Fin k := ⟨n,by omega⟩
      have hd := hc i
      change c ⟨n,by omega⟩≠c ⟨n+1,hn⟩ at hd
      rw [ih (n.lt_succ_self.trans hn)] at hd
      by_cases he : n%2=0
      · have he' : (n+1)%2≠0 := by omega
        rw [ite_eq_left he] at hd
        rw [ite_eq_right he']
        cases h0 : c 0 <;> cases h1 : c (⟨n+1,hn⟩:Fin (k+1)) <;> simp_all
      · have he' : (n+1)%2=0 := by omega
        rw [ite_eq_right he] at hd
        rw [ite_eq_left he']
        cases h0 : c 0 <;> cases h1 : c (⟨n+1,hn⟩:Fin (k+1)) <;> simp_all
  intro i
  exact h i.val i.isLt

theorem actual_XOR_event_in_two_pin_fibres {k : ℕ}
    (F : Finset (Sym2 V)) (uv : Bool) (d parity : ℕ) (P : NumberedTipPath V k)
    (X : RowState V) (hX : X∈cappedRowStates F uv d parity)
    (hSteps : ∀ i,numberedStep P i∈F)
    (hXor : ∀ i,(P.tip i∈X.1 ∧ P.tip i∉X.2) ∨ (P.tip i∈X.2 ∧ P.tip i∉X.1)) :
    ∃ b : Bool, X∈cappedPinnedRows F uv d parity
      (numberedPathPins P (fun i=>if i.val%2=0 then b else !b)) := by
  obtain ⟨c,hpin,hAlt⟩ := capped_frozen_XOR_path_colours F uv d parity P X hX hSteps hXor
  refine ⟨c 0,?_⟩
  have hEq : c=(fun i=>if i.val%2=0 then c 0 else !(c 0)) :=
    funext (fin_alternating_colour c hAlt)
  exact hEq ▸ hpin

end JSP960.BookPrivateCavity.SameM
