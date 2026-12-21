module

public import TrueFourCycleNativeInitialSignedGuard
public import TrueFourCycleNativeEffectiveRoutedRawGuard
@[expose] public section

/-! A raw-cutoff event is paid only by the reachable pivots. Even
though the ambient effective tape contains huge numbers of possible
addresses, a nonzero finite marked summand must use a coordinate
on some actual catalogue path from its first root. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def possibleBranchKeys {C O K : Type*} [DecidableEq O] [DecidableEq K]
    (cat : C→List O) (next : O→C) (key : O→K) : ℕ→C→Finset K
  | 0, _ => ∅
  | m+1, c => (cat c).toFinset.biUnion (fun o=>insert (key o) (possibleBranchKeys cat next key m (next o)))

theorem possible_branch_keys_card {C O K : Type*} [DecidableEq O] [DecidableEq K]
    (cat : C→List O) (next : O→C) (key : O→K) (ok : C→Prop) (w : ℕ)
    (hStep : ∀ c o,o∈cat c → ok (next o)) (hWidth : ∀ c,ok c→(cat c).toFinset.card≤w)
    (m : ℕ) (c : C) (hc : ok c) :
    (possibleBranchKeys cat next key m c).card+1≤(w+1)^m := by
  induction m generalizing c with
  | zero => simp [possibleBranchKeys]
  | succ m IH =>
    rw [possibleBranchKeys]
    have hLocal (o : O) (ho : o∈(cat c).toFinset) :
        (insert (key o) (possibleBranchKeys cat next key m (next o))).card≤(w+1)^m :=
      (Finset.card_insert_le _ _).trans (IH _ (hStep c o (List.mem_toFinset.mp ho)))
    have h := (Finset.card_biUnion_le_card_mul _ _ _ hLocal).trans
      (Nat.mul_le_mul_right _ (hWidth c hc))
    have hw : 1≤(w+1)^m := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ w*(w+1)^m+1 := Nat.add_le_add_right h 1
      _ ≤ w*(w+1)^m+(w+1)^m := Nat.add_le_add_left hw _
      _ = _ := by rw [pow_succ',Nat.add_mul,one_mul]

theorem paired_pivotal_path_key_in_possible_catalogue_keys
    {C O K : Type*} [DecidableEq O] [DecidableEq K]
    (cat : C→List O) (next : O→C) (key : O→K) (pivot : K) (k : ℕ)
    (p q : O→ℝ) (t : ℝ) (c : C) (path : List O)
    (h : PairedPivotPath (cat∘next) key pivot k p q t (cat c) path) :
    pivot∈possibleBranchKeys cat next key k c := by
  induction k generalizing c p q t path with
  | zero => exact h.elim
  | succ k IH =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hTail⟩ := h
      apply Finset.mem_biUnion.mpr
      refine ⟨o,List.mem_toFinset.mpr ho,?_⟩
      rcases hTail with ⟨hKey,_⟩|⟨_,_,_,hRec⟩
      · exact Finset.mem_insert.mpr (.inl hKey.symm)
      · exact Finset.mem_insert.mpr (.inr (IH q p _ (next o) rest hRec))

variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (RealRoutedEffectiveAddress Root g os ban B) := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (EffectiveScopedBase g os B ban) := Classical.decEq _

theorem nonzero_effective_brace_pivot_in_possible_catalogue_keys
    (ban : Finset Offer) (num : EffectiveScopedBase g os B ban≃Fin d)
    (i : Fin d) (q : ℕ) (a b c : Call Root g os B) (t₀ t₁ t₂ : ℝ) (x : RawTwoTape d)
    (h : activePassiveBrace i (routedBraceScore ban num q a t₀) (routedBraceScore ban num q b t₁)
        (routedBraceScore ban num q c t₂) x≠0) :
    num.symm i∈possibleBranchKeys (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) q (.inl a) := by
  obtain ⟨⟨w,s,hw⟩,_⟩ := nonzero_routed_brace_supplies_two_actual_legs_without_inducedness ban
    num i x q a b c t₀ t₁ t₂ h
  exact paired_pivotal_path_key_in_possible_catalogue_keys _ _ _ _ _ _ _ _ _ w hw

end
end JSP960.TrueFourCycle
