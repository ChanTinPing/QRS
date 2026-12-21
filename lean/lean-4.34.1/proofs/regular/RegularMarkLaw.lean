module

public import RegularMarkedReplica
@[expose] public section

/-! Reduce the screened one-assignment law to a rooted local limit
and two finite expectations per cycle. -/
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {W I : Type} [Fintype W] [Fintype I] {d : ℕ}

abbrev BanRule (d : ℕ) (W : Type) := (n : ℕ) → Pattern n d → (Fin n → W) → Prop

structure CycleValues (π : W → ℝ) (K : Kernel d W) (f : BanRule d W)
    (x : I → ℝ) (b : ℕ → ℝ) : Prop where
  total : ∑ w, π w = 1
  localTest : ∀ n i, ∀ P ∈ rings n d i, reads P (f n P)
  allCycles : ∀ n i, ∀ P ∈ rings n d i,
    mean π (fun y => weight K y P) = (1 + traceExcess x i) / (d:ℝ)^(i+1)
  forbidden : ∀ n i, ∀ P ∈ rings n d i,
    mean π (localWeight K P (f n P)) =
      (if i < 2 then 1 + traceExcess x i else b i) / (d:ℝ)^(i+1)

theorem rings_oriented {J : Type} [Fintype J] (n d : ℕ) (len : J → ℕ) :
    oriented (bundle (fun i => rings n d (len i))) := by
  have forward (i : ℕ) (P : Pattern n d) (hp : P ∈ rings n d i) (e) (he : e ∈ P) :
      e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) := by
    match i with
    | 0 => exact short_forward 0 P hp e he
    | 1 => exact short_forward 1 P hp e he
    | i+2 => exact long_forward i P hp e he
  have all (e) (he : e ∈ bundle (fun i => rings n d (len i))) :
      e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨P,hP,hE⟩ := mem_biUnion.mp hi
    exact forward _ P hP e hE
  intro e he hs
  have a := all e he
  have b := all _ hs
  simp only [Prod.fst_swap,Prod.snd_swap] at b
  omega

variable {π : W → ℝ} {K : Kernel d W} {f : BanRule d W} {x : I → ℝ} {b : ℕ → ℝ}

theorem CycleValues.complement (v : CycleValues π K f x b)
    (n i : ℕ) (P : Pattern n d) (h : P ∈ rings n d (i+2)) :
    mean π (localWeight K P (fun y => ¬f n P y)) =
      allowed x b (i+2) / (d:ℝ)^(i+2+1) := by
  rw [complement_mean,v.allCycles _ _ _ h,v.forbidden _ _ _ h,ite_eq_right (by omega),← sub_div]
  rfl

variable (E : Ensemble) (τ : (n : ℕ) → socket n d → socket n d)
    (project : (n : ℕ) → E.Sample n → Config d n) (tape : (n : ℕ) → E.Sample n → Fin n → W)

def readBan (f : BanRule d W) (n : ℕ) (ω : E.Sample n) (P : Pattern n d) :=
  f n P (tape n ω)

def singleMark (f : BanRule d W) (m J n : ℕ) : Mark (Fin m ⊕ Fin J) W n d :=
  Sum.elim (fun _ P y => ¬f n P y) (fun _ => f n)

set_option maxHeartbeats 600000 in
theorem joint_of_pins (hd : 0 < d) (v : CycleValues π K f x b)
    (record : records E τ project (readBan E tape f))
    (law : PinLaw E.weight (fun n ω => mate (τ n) (project n ω)) tape π K) :
    E.Joint project (tours τ) (fun i => cycleRate ((d:ℝ)-1) (i+2) * allowed x b (i+2))
      (firstBan ((d:ℝ)-1) x b) (admissible d) := by
  refine single_joint E τ project _ x b hd record fun m J => ?_
  have eq (n) : splitTest E τ project (readBan E tape f) m J n =
      hit (fun ω => mate (τ n) (project n ω)) (tape n) (singleMark f m J n) := by
    funext ω i P
    cases i <;> rfl
  unfold cycleLocal
  rw [funext eq]
  refine local_of_pins E.weight _ tape π K E.nonneg v.total law _ _ _ _
    (fun n i => rings_circuit (indices m J i)) (fun n => rings_oriented n d _) ?_ ?_
  · intro n i P h
    cases i with
    | inl i => exact fun a c he => not_congr (v.localTest n (i.val+2) P h a c he)
    | inr i => exact v.localTest n i.val P h
  · intro n i P h
    cases i with
    | inl i => exact v.complement n i.val P h
    | inr i => exact v.forbidden n i.val P h

def eitherRule (f : BanRule d W) : BanRule d (W × W) := fun n P => either (f n P)

private theorem pair_local (J : ℕ)
    (hπ : ∑ w, π w = 1)
    (law : PinLaw E.weight (fun n ω => mate (τ n) (project n ω)) tape π K)
    (loc : ∀ n i, ∀ P ∈ rings n d i, reads P (f n P))
    (one : ∀ n i, ∀ P ∈ rings n d i, mean π (localWeight K P (f n P)) =
        pairFactor x b i / (d:ℝ)^(i+1)) :
    cycleLocal E (fun i : Fin J => i.val)
      (fun n ω _ => bans E τ project (readBan E tape f) n ω)
      (fun i => pairFactor x b i.val) := by
  let mark : (n : ℕ) → Mark (Fin J) W n d := fun n _ => f n
  exact local_of_pins (I := Fin J) E.weight (fun n ω => mate (τ n) (project n ω)) tape
    π K E.nonneg hπ law (fun n (i : Fin J) => rings n d i.val)
    (fun i => i.val+1) (fun i => pairFactor x b i.val / (d:ℝ)^(i.val+1)) mark
    (fun _ i => rings_circuit i.val) (fun n => rings_oriented n d (fun i : Fin J => i.val))
    (fun n i => loc n i.val) (fun n i => one n i.val)

theorem moments_of_pins (t : (n : ℕ) → E.Sample n → Fin n → W × W)
    (hd : 0 < d) (v : CycleValues π K f x b)
    (record : records E τ project (readBan E t (eitherRule f)))
    (law : PinLaw E.weight (fun n ω => mate (τ n) (project n ω)) t (replica π)
      (replicaKernel K)) :
    E.Moments (bothBan ((d:ℝ)-1) x b) (admissible d) := by
  refine pair_moments E τ project (readBan E t (eitherRule f)) x b hd record fun J => ?_
  refine pair_local E τ project t (f := eitherRule f) (x := x) (b := b) J
    (replica_total π v.total) law ?_ ?_
  · exact fun n i P h => either_reads (f n P) (v.localTest n i P h)
  · exact fun n i P h => pair_expectation π K P (f n P) i x b (rings_circuit i P h).2
      (v.allCycles n i P h) (v.forbidden n i P h)

end Marked
#print axioms Marked.moments_of_pins
#print axioms Marked.joint_of_pins
end Response.Regular.PairingLimit
