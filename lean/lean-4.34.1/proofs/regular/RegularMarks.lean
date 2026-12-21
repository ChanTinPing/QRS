module

public import RegularMarkedCycles
@[expose] public section

/-! The two possible marks partition the actual cycles of a pairing.
On retained samples the allowed mark recovers the full count. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {d : ℕ} (E : Ensemble) (τ : (n : ℕ) → socket n d → socket n d)
    (project : (n : ℕ) → E.Sample n → Config d n)
    (ban : (n : ℕ) → E.Sample n → Pins (socket n d) → Prop)

def present (n : ℕ) (ω : E.Sample n) (P : Pins (socket n d)) :=
  fits (τ n) (project n ω) P

def bans (n : ℕ) (ω : E.Sample n) (P : Pins (socket n d)) :=
  present E τ project n ω P ∧ ban n ω P

def records : Prop :=
  ∀ n ω i, E.count n ω i = ((rings n d i).filter (bans E τ project ban n ω)).card

def indices (m J : ℕ) : Fin m ⊕ Fin J → ℕ :=
  Sum.elim (fun i => i.val+2) (fun i => i.val)

def splitTest (m J n : ℕ) : Test (Fin m ⊕ Fin J) (E.Sample n) n d :=
  fun ω => Sum.elim (fun _ P => present E τ project n ω P ∧ ¬ban n ω P)
    (fun _ => bans E τ project ban n ω)

def survivors (m n : ℕ) (ω : E.Sample n) (i : Fin m) :=
  ((longPins n d i.val).filter fun P => present E τ project n ω P ∧ ¬ban n ω P).card

theorem survivors_eq (hr : records E τ project ban) (m n : ℕ)
    (ω : E.Sample n) (hw : E.keep n ω) :
    survivors E τ project ban m n ω = tours τ m n (project n ω) := by
  funext i
  have he := E.clear n ω hw (i.val+2)
  rw [hr] at he
  refine congrArg Finset.card (Finset.ext fun P => ?_)
  rw [mem_filter,mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hb => ?_⟩⟩
  have hm : P ∈ (rings n d (i.val+2)).filter (bans E τ project ban n ω) :=
    mem_filter.mpr ⟨h.1,h.2,hb⟩
  rw [card_eq_zero.mp he] at hm
  exact notMem_empty _ hm

theorem split_exclusive (m J n : ℕ) :
    Exclusive (fun i => rings n d (indices m J i)) (splitTest E τ project ban m J n) := by
  intro ω i j P hi hj h g
  have hlen := (rings_circuit _ _ hi).2.symm.trans (rings_circuit _ _ hj).2
  cases i <;> cases j
  · simp [indices,Fin.ext_iff] at hlen ⊢
    exact hlen
  · exact (h.2 g.2).elim
  · exact (g.2 h.2).elim
  · simp [indices,Fin.ext_iff] at hlen ⊢
    exact hlen

variable {I : Type} [Fintype I] (x : I → ℝ) (b : ℕ → ℝ)

def singleFactor (m J : ℕ) : Fin m ⊕ Fin J → ℝ :=
  Sum.elim (fun i => allowed x b (i.val+2))
    (fun i => if i.val < 2 then 1 + traceExcess x i.val else b i.val)

def pairFactor (i : ℕ) :=
  if i < 2 then (1 + traceExcess x i)^2 else 2*(1 + traceExcess x i)*b i - b i^2

theorem single_joint (hd : 0 < d) (hr : records E τ project ban)
    (locality : ∀ m J, cycleLocal E (indices m J) (splitTest E τ project ban m J)
      (singleFactor x b m J)) :
    E.Joint project (tours τ) (fun i => cycleRate ((d:ℝ)-1) (i+2) * allowed x b (i+2))
      (firstBan ((d:ℝ)-1) x b) (admissible d) := by
  intro m
  refine ⟨survivors E τ project ban m,Eventually.of_forall (survivors_eq E τ project ban hr m),?_⟩
  intro J
  have h := cycle_factorial E _ _ _ hd (locality m J)
    (Eventually.of_forall (split_exclusive E τ project ban m J))
  have eq (n) (ω : E.Sample n) :
      number (fun i => rings n d (indices m J i)) (splitTest E τ project ban m J n) ω =
        Sum.elim (survivors E τ project ban m n ω) (fun i : Fin J => E.count n ω i) := by
    funext i
    cases i with
    | inl i =>
      refine congrArg Finset.card (Finset.ext fun P => ?_)
      rw [mem_filter,mem_filter]
      rfl
    | inr i => exact (hr n ω i).symm
  have rates : (fun i => cycleRate ((d:ℝ)-1) (indices m J i) * singleFactor x b m J i) =
      Sum.elim (firstN (fun i => cycleRate ((d:ℝ)-1) (i+2) * allowed x b (i+2)) m)
        (fun i : Fin J => firstBan ((d:ℝ)-1) x b i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simp [indices,singleFactor,firstBan,mul_ite]
  rw [rates] at h
  intro s k
  exact (h s k).congr fun n => sum_congr rfl fun ω _ => by simp only [eq]

theorem pair_moments (hd : 0 < d) (hr : records E τ project ban)
    (locality : ∀ J, cycleLocal E (fun i : Fin J => i.val)
      (fun n ω _ => bans E τ project ban n ω) (fun i => pairFactor x b i.val)) :
    E.Moments (bothBan ((d:ℝ)-1) x b) (admissible d) := by
  intro J
  have h := cycle_factorial E _ _ _ hd (locality J) (Eventually.of_forall fun n => by
    intro ω i j P hi hj _ _
    exact Fin.ext (Nat.succ.inj ((rings_circuit _ _ hi).2.symm.trans (rings_circuit _ _ hj).2)))
  have rates : (fun i : Fin J => cycleRate ((d:ℝ)-1) i.val * pairFactor x b i.val) =
      (fun i : Fin J => bothBan ((d:ℝ)-1) x b i.val) := by
    funext i
    simp [pairFactor,bothBan,eitherRate,mul_ite]
  rw [rates] at h
  intro s k
  refine (h s k).congr fun n => sum_congr rfl fun ω _ => ?_
  unfold records at hr
  simp only [number,hr]

end Marked
#print axioms Marked.single_joint
#print axioms Marked.pair_moments
end Response.Regular.PairingLimit
