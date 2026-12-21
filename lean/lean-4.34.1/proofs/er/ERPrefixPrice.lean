module

public import ERPublicScale
@[expose] public section

/-! The two remaining terms on the same physical prefix. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def portLayout (l : ℕ) : Slots (B l) ≃ Fin (2*B l) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _))).trans
    finProdFinEquiv

variable {d : ℝ} {k l i n : ℕ} {A : Type} [Fintype A]
  {hd : 0 < d} {π : Stars l A k} {rev : A → A}

def starTags (t : Tape l A k) (s : Fin (2*B l)) := (t ((portLayout l).symm s)).tag

abbrev LateRow (hd : 0 < d) (π : Stars l A k) (rev : A → A) (i n : ℕ) :=
  Buffer hd π rev n (n*B l-hiddenPairs l i) (hiddenPairs l i) (radius i)

variable (b : LateRow hd π rev i n) (lo : start (B l) (earlyPairs l i) ≤ n)

theorem reserve_ne (l i : ℕ) : NeZero (reserveSlots l i) := by
  have := B_pos l
  exact ⟨by unfold reserveSlots; omega⟩

theorem Buffer.coordinates (b : LateRow hd π rev i n) : Nonempty (Slots (n*B l)) :=
  ⟨⟨⟨0,Nat.mul_pos b.blocks (B_pos l)⟩,false⟩⟩

theorem Buffer.letters (_b : LateRow hd π rev i n) : Nonempty A := by
  obtain ⟨a,_,_⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ a, (marginal hd π).w a) ≠ 0 by rw [Probe.Law.total]; norm_num)
  exact ⟨a⟩

theorem Buffer.prefix_near :
    (b.shorter (suffix_size lo)).trial.NearStock (marginal hd π) (tolerance i) := by
  let := reserve_ne l i
  apply Buffer.near
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (B l)) (tol_pos i)
  push_cast
  linarith only [tolerance_bound l i,h]

def Buffer.prefixBill {p₀ : ℝ} (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a) :=
  letI := b.coordinates
  letI := b.letters
  letI := reserve_ne l i
  (b.shorter (suffix_size lo)).trial.publicBill starTags (portLayout l)
    (tag hd l) (tapes π) (marginal hd π) (b.prefix_near lo) (tol_pos i) h₀ hp₀ (depths i)

def Buffer.prefixAdd (t : ℕ) :=
  letI := b.coordinates
  letI := b.letters
  (b.shorter (suffix_size lo)).trial.addEntropy starTags (portLayout l)
    (tag hd l) (tapes π) t

end Response.ERLower.Macro
