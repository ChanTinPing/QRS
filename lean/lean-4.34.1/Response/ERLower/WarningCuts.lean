module

public import Response.ERLower.SocketProfile
public import Response.ERLower.Mixture
@[expose] public section

open Finset Equiv Real Response.ER Response.ER.Profile Response.Regular
open scoped Classical
noncomputable section
namespace Response.ERLower

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C]

def hardCell (h₁ h₂ : V → Option C) (i j : C) :=
  (univ : Finset V).filter (fun v => h₁ v = some i ∧ h₂ v = some j)

def changed (h₁ h₂ : V → Option C) (i j : C) :=
  (univ : Finset V).filter (fun v => h₁ v = some i ∧ h₂ v ≠ some j)

def softColour (h : V → Option C) (a : V → C) (j : C) :=
  (univ : Finset V).filter (fun v => h v = none ∧ a v = j)

omit [Fintype C] in
theorem hardCell_le_extension (h₁ h₂ : V → Option C) (a b : V → C)
    (ha : ∀ v i, h₁ v = some i → a v = i)
    (hb : ∀ v j, h₂ v = some j → b v = j) (i j : C) :
    (hardCell h₁ h₂ i j).card ≤ histogram (fun v => (a v,b v)) (i,j) := by
  rw [histogram,Fintype.card_subtype]
  apply card_le_card
  intro v hv
  obtain ⟨hi,hj⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,Prod.ext (ha v i hi) (hb v j hj)⟩

omit [Fintype C] in
/-- If a hard centre changes away from the intended target but the extension
does not change, that vertex must be soft in the second warning word. -/
theorem changed_add_cell_le (h₁ h₂ : V → Option C) (a b : V → C)
    (ha : ∀ v i, h₁ v = some i → a v = i)
    (hb : ∀ v j, h₂ v = some j → b v = j) (i j : C) :
    (changed h₁ h₂ i j).card + histogram (fun v => (a v,b v)) (i,j)
      ≤ ((univ : Finset V).filter (fun v => a v = i)).card + (softColour h₂ b j).card := by
  simp only [changed,softColour,card_filter,hist_sum,Prod.mk.injEq,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hv : h₁ v = some i ∧ h₂ v ≠ some j
  · have hi := ha v i hv.1
    by_cases hj : b v = j
    · have hz : h₂ v = none := by
        cases h : h₂ v with
        | none => rfl
        | some c =>
          have hc : c = j := (hb v c h).symm.trans hj
          exact (hv.2 (hc ▸ h)).elim
      simp [hv,hi,hj,hz]
    · simp [hv,hi,hj]
  · by_cases h : a v = i <;> by_cases h' : b v = j <;> simp [hv,h,h']

omit [DecidableEq C] in
/-- An approximate column-cap already makes all high row choices injective;
there is no need to optimize a permutation of the matrix. -/
theorem high_rows_permutation (X : C → C → ℝ) {δ ε : ℝ}
    (hn : ∀ i j, 0 ≤ X i j) (hc : ∀ j, ∑ i, X i j ≤ 1 + ε)
    (hgap : 1 + ε < 2 * (1 - δ)) (hr : ∀ i, ∃ j, 1 - δ ≤ X i j) :
    ∃ perm : Perm C, ∀ i, 1 - δ ≤ X i (perm i) := by
  classical
  choose f hf using hr
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hu : ({i,j} : Finset C) ⊆ univ := subset_univ _
    have hsum := sum_le_sum_of_subset_of_nonneg hu (fun a _ _ => hn a (f j))
    simp only [sum_insert (notMem_singleton.mpr hne),sum_singleton] at hsum
    have hx := hc (f j)
    have hi := hf i
    have hj := hf j
    rw [hij] at hi
    linarith
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩,hf⟩


/-- The hard-centre mixed test implies the socket mixed test once the physical
vertex/socket discrepancy and the second extension's soft-colour budget are paid.
The latter is not inferred from the hard-centre table alone. -/
theorem mixed_of_warning_extensions (h₁ h₂ : V → Option C) (a b : V → C)
    (p : Probe.Law (C × C)) {k δ scale γ β ε σ Θ : ℝ}
    (hk : 0 ≤ k) (hs : 0 ≤ scale)
    (ha : ∀ v i, h₁ v = some i → a v = i)
    (hb : ∀ v j, h₂ v = some j → b v = j)
    (hbig : ∃ i j, δ + γ ≤ scale * (hardCell h₁ h₂ i j).card)
    (hfar : ∀ perm : Perm C, ∃ i, Θ < scale * (changed h₁ h₂ i (perm i)).card)
    (hshift : ∀ i j, |k * p.w (i,j) -
      scale * histogram (fun v => (a v,b v)) (i,j)| ≤ γ)
    (hrow : ∀ i, scale * ((univ : Finset V).filter (fun v => a v = i)).card ≤ 1+β)
    (hsoft : ∀ j, scale * (softColour h₂ b j).card ≤ σ)
    (hcol : ∀ j, ∑ i, k * p.w (i,j) ≤ 1+ε)
    (hgap : 1 + ε < 2 * (1-δ)) (hmargin : δ + γ + β + σ ≤ Θ) :
    Mixed k δ p := by
  constructor
  · obtain ⟨i,j,hi⟩ := hbig
    have hh : ((hardCell h₁ h₂ i j).card : ℝ) ≤ histogram (fun v => (a v,b v)) (i,j) := by
      exact_mod_cast hardCell_le_extension h₁ h₂ a b ha hb i j
    exact ⟨i,j,by linarith only [hi,(abs_le.mp (hshift i j)).1,mul_le_mul_of_nonneg_left hh hs]⟩
  · by_contra! h
    obtain ⟨perm,hperm⟩ := high_rows_permutation (fun i j => k * p.w (i,j))
      (fun i j => mul_nonneg hk (p.nonneg (i,j))) hcol hgap
      (fun i => Exists.imp (fun j => le_of_lt) (h i))
    obtain ⟨i,hh⟩ := hfar perm
    have hc : ((changed h₁ h₂ i (perm i)).card : ℝ) + histogram (fun v => (a v,b v)) (i,perm i)
        ≤ ((univ : Finset V).filter (fun v => a v = i)).card + (softColour h₂ b (perm i)).card := by
      exact_mod_cast (changed_add_cell_le h₁ h₂ a b ha hb i (perm i))
    have htotal := mul_le_mul_of_nonneg_left hc hs
    have hperm' := hperm i
    have hs' := (abs_le.mp (hshift i (perm i))).2
    linarith only [hh,htotal,hperm',hs',hrow i,hsoft (perm i),hmargin]

end Response.ERLower

#print axioms Response.ERLower.hardCell_le_extension
#print axioms Response.ERLower.changed_add_cell_le
#print axioms Response.ERLower.high_rows_permutation
#print axioms Response.ERLower.mixed_of_warning_extensions
