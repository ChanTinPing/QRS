module

public import Response.ER.Samples
public import Response.ER.Shuffle
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V D : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {m k r : ℕ}

abbrev Slots (m : ℕ) := Fin m × Bool

def read (w : Slots m → V) : Delay.Sample V m := fun i => (w (i,false),w (i,true))

def endpoints (V : Type) (m : ℕ) : (Slots m → V) ≃ Delay.Sample V m where
  toFun := read
  invFun a i := if i.2 then (a i.1).2 else (a i.1).1
  left_inv w := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv a := by funext i; rfl

omit [Nontrivial V] [DecidableEq V] in
theorem iid_flat (X I : Type) [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (w : I → X) :
    (iid (Probe.uniform X) I).w w = (Fintype.card (I → X):ℝ)⁻¹ := by
  simp [iid,Probe.uniform]

omit [DecidableEq V] in
theorem flatten (f : Delay.Sample V m → ℝ) :
    avg (iid (Probe.uniform V) (Slots m)) (fun a => f (read a)) = avg (Delay.inputs V m) f := by
  rw [avg,avg,← Equiv.sum_comp (endpoints V m)]
  apply sum_congr rfl
  intro a _
  rw [iid_flat,Delay.inputs,iid_flat,Fintype.card_congr (endpoints V m)]
  rfl

open scoped Classical in
def possible (k r : ℕ) (w : Slots m → V) :=
  if ∃ σ : V → Fin k, (Delay.conflicts (read w) σ).card ≤ r then (1:ℝ) else 0

omit [Nontrivial V] in
theorem possible_rename (w : Slots m → V) (e : Perm V) :
    possible k r (e ∘ w) = possible k r w := by
  have h : (∃ σ : V → Fin k, (Delay.conflicts (read (e ∘ w)) σ).card ≤ r) ↔
      ∃ σ : V → Fin k, (Delay.conflicts (read w) σ).card ≤ r := by
    constructor
    · rintro ⟨σ,hσ⟩
      exact ⟨σ ∘ e,hσ⟩
    rintro ⟨σ,hσ⟩
    refine ⟨σ ∘ e.symm,le_trans (le_of_eq (congrArg Finset.card ?_)) hσ⟩
    apply filter_congr
    intro i _
    simp [read]
  unfold possible
  split <;> split <;> first | rfl | tauto

theorem raw_support :
    avg (iid (Probe.uniform V) (Slots m)) (possible k r) ≤
      Delay.H (Delay.raw V) (Delay.win (Fin k) r) m ∅ := by
  rw [← Delay.law,← flatten]
  apply Probe.mono
  intro a
  unfold possible
  split
  · rename_i hh
    obtain ⟨σ,hs⟩ := hh
    rw [Delay.repair hs]
  exact Delay.win_low _ _ _

def permWeight (m : ℕ) := (Probe.uniform (Perm (Slots m))).w

def price (d : ℝ) (w : Slots m → V) (h : V → D) [Fintype D] [DecidableEq D] :=
  ways V (histogram h) * ∏ v, poissonMass d (histogram w v)

variable [Fintype D] [DecidableEq D]

theorem forget {d : ℝ} (hd : 0 ≤ d) (w : Slots m → V) (h : V → D) (val : D → ℕ)
    (hv : Function.Injective val) (hw : histogram w = val ∘ h)
    (z : Perm (Slots m) → ℝ)
    (hs : ∀ e, z e ≠ 0 → ∃ σ : V → Fin k, (Delay.conflicts (read (w ∘ e)) σ).card ≤ r) :
    price d w h * success (permWeight m) z ≤
      Delay.H (Delay.raw V) (Delay.win (Fin k) r) m ∅ := by
  have hm : success (permWeight m) z ≤ shuffle w (possible k r) := by
    rw [success,shuffle,Finset.sum_div]
    apply sum_le_sum
    intro e _
    split
    · unfold possible
      split <;> positivity
    rename_i he
    rw [possible,ite_eq_left (hs e he),one_div]
    exact le_rfl
  apply le_trans _ (raw_support (V := V) (m := m))
  apply le_trans _ (sample_lower w (possible k r)
    (fun _ => by unfold possible; split <;> norm_num) possible_rename h val hv hw hd)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg
    (sum_nonneg fun _ _ => by split <;> norm_num) (prod_nonneg fun _ _ => mass_nonneg hd _))
end Response.ER.Profile
