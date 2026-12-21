module

public import ERFreshRank
public import ERAdditionFees
public import ERPriceSteps
@[expose] public section

/-! For every depth the entire entropy gap has a single short-test
witness on the enlarged public output. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l i n m t : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

variable {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

theorem gap_witness [Nonempty (C l)] [Nonempty (Slots (n*B l))]
    (b : LateRow hd (P l) (rev l) i n) (lo : start (B l) (earlyPairs l i) ≤ n)
    (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ F : FullLog l (C l) (n+1) t → ℝ, IsShort fullCode c F ∧
      freshGap hd rev P l i n b lo t ≤
        avg (unnamed ((b.shorter (suffix_size lo)).newLog t)) F -
        avg (withPins (tag hd l) (reports hd rev P l i)
          (publicPins hd (P l) (rev l) (hiddenPairs l i)) (n+1) t)
          (fun o => F (displayLog o)) +
          Fintype.card (Digits l (C l) (n+1) t)*Real.exp (-c) := by
  let a := b.shorter (suffix_size lo)
  let p := withPins (tag hd l) (reports hd rev P l i)
    (publicPins hd (P l) (rev l) (hiddenPairs l i)) (n+1) t
  obtain ⟨F,hf,cmp⟩ := Observation.compare_entropy fullCode full_inj hc (push p displayLog)
    (unnamed (a.newLog t))
  erw [SATGraph.avg_push p displayLog F,entropy_push_eq p displayLog (fun _ _ _ _ h => display_inj t h)] at cmp
  unfold freshGap
  refine ⟨F,hf,le_trans (sub_le_sub ?_ le_rfl) cmp⟩
  have hh := forget_role (a.newLog t)
  rw [a.new_entropy t] at hh
  exact hh

#print axioms gap_witness
end Response.ERLower.Macro
