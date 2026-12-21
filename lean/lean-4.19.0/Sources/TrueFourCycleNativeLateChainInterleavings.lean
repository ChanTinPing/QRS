module

public import TrueFourCycleNativeClockInterleavings
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
@[expose] public section

/-! From physical chronological chains to the finite cabinet of
paid total-order chambers. There is no enumeration of all orders
of the ordinary labels. Fixed subchain orders cost at most one
symbol from the chain alphabet per charged clock. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal List
noncomputable section

private def clockValueRangeEquiv {m : ℕ} (x : Fin m→ℝ) (hx : Function.Injective x) :
    Fin m≃(Finset.univ.image x : Finset ℝ) := by
  classical
  exact Equiv.ofBijective (fun i=>⟨x i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun a b h=>hx (congrArg Subtype.val h),fun z=>by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
      exact ⟨i,Subtype.ext hi⟩⟩

theorem injective_clocks_have_chronological_permutation {m : ℕ}
    (x : Fin m→ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin m),StrictMono (x∘σ) := by
  classical
  let S := (Finset.univ.image x : Finset ℝ)
  let e := clockValueRangeEquiv x hx
  have hS : S.card=m := by
    simp only [S,Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
  let τ := S.orderIsoOfFin hS
  let σ : Equiv.Perm (Fin m) := τ.toEquiv.trans e.symm
  refine ⟨σ,fun i j h=>?_⟩
  have key (k : Fin m) : x (σ k)=(τ k).val := by
    change (e (e.symm (τ k))).val=(τ k).val
    rw [Equiv.apply_symm_apply]
  change x (σ i)<x (σ j)
  rw [key,key]
  exact τ.strictMono h

set_option maxHeartbeats 3200000 in
theorem chronological_permutation_of_fixed_clocks_respects_declared_chains
    {m : ℕ} {J : Type*} [DecidableEq J]
    (p : Fin m→J) (word : J→List (Fin m))
    (hWord : ∀ j i,i∈word j↔p i=j)
    (x : Fin m→ℝ) (hx : Function.Injective x)
    (hMon : ∀ j,(word j).Pairwise (fun a b=>x a<x b)) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ j,clockColorSlice p j (List.ofFn (fun i=>σ i))=word j) ∧
      StrictMono (x∘σ) := by
  classical
  obtain ⟨σ,hσ⟩ := injective_clocks_have_chronological_permutation x hx
  refine ⟨σ,fun j=>?_,hσ⟩
  let l := List.ofFn (fun i=>σ i)
  let l' := clockColorSlice p j l
  have hl : l.Pairwise (fun a b=>x a<x b) := (List.pairwise_ofFn).mpr hσ
  have hl' : l'.Pairwise (fun a b=>x a<x b) :=
    hl.sublist List.filter_sublist
  have nodup_of_chain (q : List (Fin m)) (hq : q.Pairwise (fun a b=>x a<x b)) : q.Nodup :=
    hq.imp (fun (h : x _ < x _)=>fun heq=>h.ne (congrArg x heq))
  have hMem (i : Fin m) : i∈l'↔i∈word j := by
    rw [hWord]
    have hi : i∈l := List.mem_ofFn.mpr ⟨σ.symm i,σ.apply_symm_apply i⟩
    simp [l',clockColorSlice,hi]
  have hPerm : l'.Perm (word j) :=
    (List.perm_ext_iff_of_nodup (nodup_of_chain _ hl') (nodup_of_chain _ (hMon j))).mpr hMem
  letI : IsAntisymm (Fin m) (fun a b=>x a≤x b) := ⟨fun a b h₁ h₂=>hx (le_antisymm h₁ h₂)⟩
  exact List.eq_of_perm_of_sorted hPerm (hl'.imp (fun h=>le_of_lt h))
    ((hMon j).imp (fun h=>le_of_lt h))

/-- The charged old, named, and private subchains need only their
own fixed relative orders. If each full-order chamber is priced
using simultaneous old/fresh mass, the actual event loses the
alphabet-size exponential, not a factorial of possible orders. -/
theorem measure_paid_event_with_fixed_chain_chronologies
    {Y J : Type*} [MeasurableSpace Y] [Fintype J] [DecidableEq J] {m : ℕ}
    (p : Fin m→J) (word : J→List (Fin m))
    (hWord : ∀ j i,i∈word j↔p i=j)
    (μ : Measure Y) (E : Set Y) (clock : Y→Fin m→ℝ)
    (hInj : ∀ y∈E,Function.Injective (clock y))
    (hOrd : ∀ y∈E,∀ j,(word j).Pairwise (fun a b=>clock y a<clock y b))
    (bound : ℝ≥0∞)
    (hCell : ∀ σ : clockInterleavings p word,
      μ (E∩{y | StrictMono (clock y∘σ.val)})≤bound) :
    μ E≤((Fintype.card J : ℝ≥0∞)^m)*bound := by
  classical
  let A (σ : clockInterleavings p word) := E∩{y | StrictMono (clock y∘σ.val)}
  have hCover : E⊆⋃ σ,A σ := by
    intro y hy
    obtain ⟨σ,hChain,hS⟩ :=
      chronological_permutation_of_fixed_clocks_respects_declared_chains p word hWord
        (clock y) (hInj y hy) (hOrd y hy)
    exact Set.mem_iUnion.mpr ⟨⟨σ,hChain⟩,hy,hS⟩
  exact (measure_mono hCover).trans (measure_clock_interleaving_union_le p word μ A bound hCell)


/-- Ranks may tie across chains, but not within one chain. Sorting
the fixed integer-coded ranks, independently of the tape, constructs
the required declared order for each chain.  Thus there is no extra
per-mark cost for choosing its position within a decoded chain. -/
theorem fixed_rank_chain_words {m : ℕ} {J : Type*} [DecidableEq J]
    (p : Fin m→J) (rank : Fin m→ℕ) (hRank : ∀ a b,p a=p b → rank a=rank b → a=b) :
    ∃ word : J→List (Fin m),
      (∀ j i,i∈word j↔p i=j) ∧
      ∀ j,(word j).Pairwise (fun a b=>rank a<rank b) := by
  classical
  let r (i : Fin m) : ℝ := ((m*rank i+i.val : ℕ):ℝ)
  have hStrict (a b : Fin m) (h : rank a<rank b) : r a<r b := by
    unfold r
    exact_mod_cast (show m*rank a+a.val<m*rank b+b.val from calc
      _ < m*rank a+m := Nat.add_lt_add_left a.isLt _
      _ = m*(rank a+1) := by rw [Nat.mul_succ]
      _ ≤ m*rank b := Nat.mul_le_mul_left _ h
      _ ≤ _ := Nat.le_add_right _ _)
  have hr : Function.Injective r := by
    intro a b hab
    have hRank' : rank a=rank b := by
      rcases lt_trichotomy (rank a) (rank b) with h|h|h
      · exact ((hStrict a b h).ne hab).elim
      · exact h
      · exact ((hStrict b a h).ne hab.symm).elim
    change ((m*rank a+a.val : ℕ):ℝ)=((m*rank b+b.val : ℕ):ℝ) at hab
    have hVal : m*rank a+a.val=m*rank b+b.val := by exact_mod_cast hab
    rw [hRank'] at hVal
    exact Fin.ext (Nat.add_left_cancel hVal)
  obtain ⟨σ,hσ⟩ := injective_clocks_have_chronological_permutation r hr
  let l := List.ofFn (fun i=>σ i)
  let word j := clockColorSlice p j l
  have hMem (j : J) (i : Fin m) : i∈word j↔p i=j := by
    have hi : i∈l := List.mem_ofFn.mpr ⟨σ.symm i,σ.apply_symm_apply i⟩
    simp [word,clockColorSlice,hi]
  refine ⟨word,hMem,fun j=>?_⟩
  have hSorted : l.Pairwise (fun a b=>r a<r b) := (List.pairwise_ofFn).mpr hσ
  have hChain := hSorted.sublist (show word j<+l from List.filter_sublist)
  apply List.pairwise_iff_get.mpr
  intro i k hik
  have hr₀ := List.pairwise_iff_get.mp hChain i k hik
  let a := (word j).get i
  let b := (word j).get k
  change r a<r b at hr₀
  change rank a<rank b
  rcases lt_trichotomy (rank a) (rank b) with hlt|heq|hgt
  · exact hlt
  · have hp := ((hMem j a).mp (List.get_mem _ _)).trans ((hMem j b).mp (List.get_mem _ _)).symm
    rw [hRank a b hp heq] at hr₀
    exact (lt_irrefl _ hr₀).elim
  · exact ((lt_asymm (hStrict b a hgt)) hr₀).elim


/-- Pricing after a finite assignment to the old word, named phase
and fresh private chain. The rank of a clock can depend on which
chain has been selected for it, but must already be fixed by that
choice and the decoded code. The history may select the assignment
adaptively: the bound is a union, not conditioning on the choice. -/
theorem adaptive_decoded_chain_assignment_mass
    {Y J : Type*} [MeasurableSpace Y] [Fintype J] [DecidableEq J] {m : ℕ}
    (μ : Measure Y) (E : Set Y) (clock : Y→Fin m→ℝ)
    (rank : (Fin m→J)→Fin m→ℕ)
    (hRank : ∀ p a b,p a=p b → rank p a=rank p b → a=b)
    (hCover : ∀ y∈E,∃ p : Fin m→J,Function.Injective (clock y) ∧
      ∀ a b,p a=p b → rank p a<rank p b → clock y a<clock y b)
    (bound : ℝ≥0∞)
    (hCell : ∀ (p : Fin m→J) (σ : Equiv.Perm (Fin m)),
      μ ({y∈E | Function.Injective (clock y) ∧
        (∀ a b,p a=p b → rank p a<rank p b → clock y a<clock y b)} ∩
        {y | StrictMono (clock y∘σ)})≤bound) :
    μ E≤((Fintype.card J : ℝ≥0∞)^m)^2*bound := by
  classical
  let Q := Fin m→J
  let F (p : Q) := {y∈E | Function.Injective (clock y) ∧
    ∀ a b,p a=p b → rank p a<rank p b → clock y a<clock y b}
  have hSome : E⊆⋃ p,F p := by
    intro y hy
    obtain ⟨p,hInj,hOrd⟩ := hCover y hy
    exact Set.mem_iUnion.mpr ⟨p,hy,hInj,hOrd⟩
  have hEach (p : Q) : μ (F p)≤((Fintype.card J : ℝ≥0∞)^m)*bound := by
    obtain ⟨word,hW,hOrder⟩ := fixed_rank_chain_words p (rank p) (hRank p)
    apply measure_paid_event_with_fixed_chain_chronologies p word hW μ (F p) clock
      (fun _ hy=>hy.2.1) _ bound (fun σ=>hCell p σ.val)
    intro y hy j
    apply List.pairwise_iff_get.mpr
    intro i k hk
    have hi := (hW j _).mp (List.get_mem (word j) i)
    have hk' := (hW j _).mp (List.get_mem (word j) k)
    exact hy.2.2 _ _ (hi.trans hk'.symm) (List.pairwise_iff_get.mp (hOrder j) i k hk)
  calc
    _ ≤ μ (⋃ p,F p) := measure_mono hSome
    _ ≤ ∑ p,μ (F p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Q,((Fintype.card J : ℝ≥0∞)^m)*bound :=
      Finset.sum_le_sum (fun p _=>hEach p)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Q,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow,sq,mul_assoc]

/-- The selected replica slots may change with the finite decoded assignment. -/
theorem adaptive_decoded_clock_and_chain_assignment_mass
    {Y J : Type*} [MeasurableSpace Y] [Fintype J] [DecidableEq J] {m : ℕ}
    (μ : Measure Y) (E : Set Y) (clock : (Fin m→J)→Y→Fin m→ℝ)
    (rank : (Fin m→J)→Fin m→ℕ)
    (hRank : ∀ p a b,p a=p b → rank p a=rank p b → a=b)
    (hCover : ∀ y∈E,∃ p : Fin m→J,Function.Injective (clock p y) ∧
      ∀ a b,p a=p b → rank p a<rank p b → clock p y a<clock p y b)
    (bound : ℝ≥0∞)
    (hCell : ∀ (p : Fin m→J) (σ : Equiv.Perm (Fin m)),
      μ ({y∈E | Function.Injective (clock p y) ∧
        (∀ a b,p a=p b → rank p a<rank p b → clock p y a<clock p y b)} ∩
        {y | StrictMono (clock p y∘σ)})≤bound) :
    μ E≤((Fintype.card J : ℝ≥0∞)^m)^2*bound := by
  classical
  let Q := Fin m→J
  let F (p : Q) := {y∈E | Function.Injective (clock p y) ∧
    ∀ a b,p a=p b → rank p a<rank p b → clock p y a<clock p y b}
  have hSome : E⊆⋃ p,F p := by
    intro y hy
    obtain ⟨p,hInj,hOrd⟩ := hCover y hy
    exact Set.mem_iUnion.mpr ⟨p,hy,hInj,hOrd⟩
  have hEach (p : Q) : μ (F p)≤((Fintype.card J : ℝ≥0∞)^m)*bound := by
    obtain ⟨word,hW,hOrder⟩ := fixed_rank_chain_words p (rank p) (hRank p)
    apply measure_paid_event_with_fixed_chain_chronologies p word hW μ (F p) (clock p)
      (fun _ hy=>hy.2.1) _ bound (fun σ=>hCell p σ.val)
    intro y hy j
    apply List.pairwise_iff_get.mpr
    intro i k hk
    have hi := (hW j _).mp (List.get_mem (word j) i)
    have hk' := (hW j _).mp (List.get_mem (word j) k)
    exact hy.2.2 _ _ (hi.trans hk'.symm) (List.pairwise_iff_get.mp (hOrder j) i k hk)
  calc
    _ ≤ μ (⋃ p,F p) := measure_mono hSome
    _ ≤ ∑ p,μ (F p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Q,((Fintype.card J : ℝ≥0∞)^m)*bound :=
      Finset.sum_le_sum (fun p _=>hEach p)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Q,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow,sq,mul_assoc]

end
end JSP960.TrueFourCycle

