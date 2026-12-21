module

public import CriticalQueryIndependentShortPieces
public import CriticalQueryShortPieceMarginal
@[expose] public section

/-! A checked geometric reduced-piece description turns the physical
pointwise upper into a genuine normalized independent forest reference.
Each physical piece uses only its local parent labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V]

def ReducedStencilSource.parentIndex {F : AbstractOrdinalFIFO} {m : ℕ}
    {p : Fin m→ℕ} {i : Fin m} (S : ReducedStencilSource F p i) : Option (Fin m) :=
  match S with
  | .short q _ _ => some q
  | _ => none

def ReducedStencilSource.multiplier {F : AbstractOrdinalFIFO} {m : ℕ}
    {p : Fin m→ℕ} {i : Fin m} (S : ReducedStencilSource F p i) : ℝ :=
  match S with
  | .mixed s _ _ => (2:ℝ)^s*4
  | _ => 2

theorem reduced_source_multiplier_nonneg {F : AbstractOrdinalFIFO} {m : ℕ}
    {p : Fin m→ℕ} {i : Fin m} (S : ReducedStencilSource F p i) : 0≤S.multiplier := by
  cases S <;> simp [ReducedStencilSource.multiplier]

def ReducedStencilSource.intoSigma {F : AbstractOrdinalFIFO} {m : J→ℕ}
    (p : (b : J)→Fin (m b)→ℕ) (b : J) (i : Fin (m b))
    (S : ReducedStencilSource F (p b) i) :
    ReducedStencilSource F (fun w : Sigma (fun b=>Fin (m b))=>p w.1 w.2) ⟨b,i⟩ :=
  match S with
  | .root hp => .root hp
  | .mixed s path ht => .mixed s path ht
  | .short j hlt hp => .short ⟨b,j⟩ hlt hp

omit [DecidableEq V] in
theorem reduced_source_sigma_weight {F : AbstractOrdinalFIFO} {m : J→ℕ}
    (p : (b : J)→Fin (m b)→ℕ) (b : J) (i : Fin (m b))
    (S : ReducedStencilSource F (p b) i) (P : V→FiniteLaw V) (v : (b : J)→Fin (m b)→V)
    [Nonempty V] :
    (S.intoSigma p b i).weight P (fun w=>v w.1 w.2)=
      S.multiplier*(shortPieceKernel (uniformFinite V) P
        (fun j=>if j=i then S.parentIndex else none) (v b) i).mass (v b i) := by
  classical
  cases S <;> simp [ReducedStencilSource.intoSigma,ReducedStencilSource.weight,
    ReducedStencilSource.multiplier,ReducedStencilSource.parentIndex,shortPieceKernel,uniformFinite]
  · ring
  · ring

omit [DecidableEq V] in
theorem reduced_source_sigma_weight_with_local_roster {F : AbstractOrdinalFIFO} {m : J→ℕ}
    (p : (b : J)→Fin (m b)→ℕ) (b : J) (i : Fin (m b))
    (S : (b : J)→∀ i,ReducedStencilSource F (p b) i)
    (P : V→FiniteLaw V) (v : (b : J)→Fin (m b)→V) [Nonempty V] :
    ((S b i).intoSigma p b i).weight P (fun w=>v w.1 w.2)=
      (S b i).multiplier*(shortPieceKernel (uniformFinite V) P
        (fun j=>(S b j).parentIndex) (v b) i).mass (v b i) := by
  have H := reduced_source_sigma_weight p b i (S b i) P v
  rw [H]
  unfold shortPieceKernel
  simp only [if_pos rfl,if_true]

theorem reduced_piece_local_earlier {F : AbstractOrdinalFIFO} {J : Type*} (m : J→ℕ)
    (p : (b : J)→Fin (m b)→ℕ) (b : J) (hp : StrictMono (p b))
    (S : (b : J)→∀ i,ReducedStencilSource F (p b) i) :
    ∀ i j,(S b i).parentIndex=some j→j < i := by
  intro i j h
  cases hs : S b i with
  | root hP => rw [hs] at h; cases h
  | mixed n road hE => rw [hs] at h; cases h
  | short parent hlt hP =>
    rw [hs] at h
    have hJ : parent=j := Option.some.inj h
    exact hJ ▸ hp.lt_iff_lt.mp hlt

#print axioms reduced_source_sigma_weight_with_local_roster
end
end JSP960.CriticalQuery.FixedSample
