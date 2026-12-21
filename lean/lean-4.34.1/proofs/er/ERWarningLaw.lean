module

public import ERPathExterior
public import Response.ERLower.StarBayes
@[expose] public section

/-! Condition the actual product law of incoming letters on a
nonempty missing set. No history is used in this conditioning. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

abbrev Inputs (n : ℕ) := Fin n → UnitInterval
abbrev Word (k n : ℕ) := Fin n → Option (Fin k)

def prior (u : UnitInterval) : Channel.Letter k where
  p _ := (1-u.val)/k
  nn _ := div_nonneg (sub_nonneg.mpr u.property.2) (Nat.cast_nonneg _)
  sub := by
    have ne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ ne]
    exact sub_le_self _ u.property.1

def theta (u : UnitInterval) := letterLaw (prior hk u)

theorem theta_blank (u : UnitInterval) : (theta hk u).w none = u.val := by
  have ne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  change 1-(∑ _ : Fin k, (1-u.val)/(k:ℝ)) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ ne]
  ring

def product (u : Inputs n) := tensor (theta hk ∘ u)

theorem eval_prior (u : Inputs n) (f : State k → ℝ) :
    Channel.E (List.ofFn (prior hk ∘ u)) f = eval (inputs u) f := by
  induction n generalizing f with
  | zero => simp [inputs,Channel.E,eval]
  | succ n ih =>
    rw [List.ofFn_succ,Channel.E]
    change Channel.E (List.ofFn (prior hk ∘ (fun j => u j.succ)))
      (Channel.step (prior hk (u 0)) f) = _
    rw [ih]
    have eq : Channel.step (prior hk (u 0)) f = ER.step (u 0) f := by
      funext s
      have h := theta_blank hk (u 0)
      change 1-(∑ i, (prior hk (u 0)).p i) = _ at h
      rw [Channel.step,ER.step,h,mul_sum]
      rfl
    rw [eq]
    unfold inputs
    rw [List.ofFn_succ,eval]

theorem product_eval (u : Inputs n) (f : State k → ℝ) :
    avg (product hk u) (fun w => f (physicalMissing w)) = eval (inputs u) f := by
  rw [← eval_prior hk,actual_word_eval]
  rfl

theorem mem_missing (w : Word k n) (a : Fin k) :
    a ∈ physicalMissing w ↔ ∀ b, w b ≠ some a := by
  induction n with
  | zero => simp [physicalMissing]
  | succ n ih =>
    let t := fun j : Fin n => w j.succ
    have e : physicalMissing w = eraseNamed (w 0) (physicalMissing t) := by
      unfold physicalMissing
      rw [List.ofFn_succ]
      rfl
    rw [e,Fin.forall_fin_succ]
    cases h : w 0 with
    | none => simpa [eraseNamed,t] using ih t
    | some c =>
      simp only [eraseNamed,mem_erase,ih,ne_eq,Option.some.injEq]
      exact and_congr ne_comm Iff.rfl

def conditional (u : Inputs n) : Probe.Law (Word k n) where
  w x := (product hk u).w x * ER.live (physicalMissing x) / ER.Z k (inputs u)
  nonneg x := div_nonneg (mul_nonneg ((product hk u).nonneg x)
    (by unfold ER.live; split <;> norm_num)) (z_pos hk _).le
  total := by
    rw [← sum_div]
    exact (congrArg (fun z => z / ER.Z k (inputs u)) (product_eval hk u ER.live)).trans
      (div_self (z_pos hk u).ne')

theorem conditional_support {u : Inputs n} {w : Word k n} (hw : (conditional hk u).w w ≠ 0) :
    (physicalMissing w).Nonempty := by
  by_contra h
  simp [conditional,ER.live,not_nonempty_iff_eq_empty.mp h] at hw

def without (w : Word k n) (b : Fin n) : State k :=
  univ.filter (fun t => ∀ a, a ≠ b → w a ≠ some t)

def outgoing (w : Word k n) (b : Fin n) :=
  if h : ∃ a, without w b = {a} then some h.choose else none

theorem outgoing_iff (w : Word k n) (b : Fin n) (a : Fin k) :
    outgoing w b = some a ↔ without w b = {a} := by
  unfold outgoing
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => h.choose_spec.trans (congrArg (fun x => ({x} : State k)) e),
      fun e => singleton_inj.mp (h.choose_spec.symm.trans e)⟩
  next h => simp [show without w b ≠ {a} from fun eq => h ⟨a,eq⟩]

theorem legal {u : Inputs n} {w : Word k n} (hw : (conditional hk u).w w ≠ 0) :
    Macro.legal w (outgoing w) := by
  obtain ⟨a,ha⟩ := conditional_support hk hw
  exact ⟨⟨a,(mem_missing w a).mp ha⟩,outgoing_iff _⟩

#print axioms Response.ERLower.WordKernel.legal
end Response.ERLower.WordKernel
