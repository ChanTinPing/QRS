module

public import CriticalQueryCanonicalEarlyLaw
public import CriticalQueryPopulationExposureCap
public import CriticalQueryActualTotalSquare
@[expose] public section

/-!
# True quota and population bounds on real width-capped prefixes
All deletions of unknown *coordinates* come from actual queried
neighborhoods and forced singleton roots. The retained quota separately
counts discovered vertices, including ones still waiting in the queue.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem forced_roots_card (i : ℕ) (hi : i≤K) : (C.state i).roots.card ≤ i := by
  have h {T F : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o F) :
      F.roots.card≤T.roots.card+1 := by
    cases h with
    | pop => exact Nat.le_succ _
    | restart => exact card_insert_le _ _
  induction i with
  | zero => simp [C.initial,initialState]
  | succ i ih =>
    exact (h (C.transitions i (by omega))).trans (Nat.add_le_add_right (ih (by omega)) _)

theorem true_exposed_card_bound (hS : S⊆P) (i : ℕ) (hi : i≤K) (D : ℕ)
    (hD : ∀ x∈P,(hostHits G x P).card≤D) :
    trueExposed C i ≤ i*(D+1) := by
  let A := neighborUnion G P (C.state i).processed
  let R := (C.state i).roots
  have hA : A.card ≤ i*D := by
    calc
      _ ≤ ∑ x∈(C.state i).processed,(hostHits G x P).card := card_biUnion_le
      _ ≤ ∑ _x∈(C.state i).processed,D := sum_le_sum fun x hx=>
        hD x (hS (C.retained_subset hS i hi (mem_union_left _ hx)))
      _ = (C.state i).processed.card*D := by simp
      _ ≤ _ := Nat.mul_le_mul_right D (C.processed_card i hi)
  have hR : R.card ≤ i := C.forced_roots_card i hi
  have hE : trueExposed C i=(P∩(R∪A)).card := by
    unfold trueExposed
    rw [C.population i hi]
    let X := P∩(R∪A)
    have hx : actualUnseen G P (C.state i).processed R=P\X := by
      unfold actualUnseen X A
      ext a
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [hx,card_sdiff_of_subset (show X⊆P from inter_subset_left)]
    exact Nat.sub_sub_self (card_le_card (show X⊆P from inter_subset_left))
  rw [hE]
  calc
    _ ≤ (R∪A).card := card_le_card inter_subset_right
    _ ≤ R.card+A.card := card_union_le _ _
    _ ≤ i+i*D := Nat.add_le_add hR hA
    _ = _ := by ring

theorem true_retained_quota_count (hS : S⊆P) (i : ℕ) (hi : i≤K) :
    (S∩(C.state i).unseen).card = S.card-(knownRetained (C.state i)).card := by
  let U := (C.state i).unseen
  let A := knownRetained (C.state i)
  have hT := C.invariant hS i hi
  have hA : A⊆S := C.retained_subset hS i hi
  have hAU : Disjoint A U := disjoint_union_left.mpr ⟨hT.2.2.2.2.1,hT.2.2.1⟩
  have hEq : S∩U=S\A := by
    ext z
    constructor
    · intro hz
      exact mem_sdiff.mpr ⟨(mem_inter.mp hz).1,fun h=>disjoint_left.mp hAU h (mem_inter.mp hz).2⟩
    · intro hz
      obtain ⟨hzS,hzA⟩ := mem_sdiff.mp hz
      exact mem_inter.mpr ⟨hzS,(mem_union.mp (hT.2.2.2.2.2.1 hzS)).resolve_left hzA⟩
  rw [hEq,card_sdiff_of_subset hA]

theorem true_remaining_quota_lower (hS : S⊆P) (i : ℕ) (hi : i≤K) (W : ℕ)
    (hW : (active (C.state i).queue).length ≤ W) :
    S.card-(i+W) ≤ (S∩(C.state i).unseen).card := by
  rw [C.true_retained_quota_count hS i hi]
  apply Nat.sub_le_sub_left
  apply (card_union_le _ _).trans
  have hQ : (oldActive (C.state i)).card≤W :=
    (List.toFinset_card_le _).trans hW
  exact Nat.add_le_add (C.processed_card i hi) hQ

theorem true_coarse_live_rates (hS : S⊆P) (i : ℕ) (hi : i≤K) (W D : ℕ)
    (hW : (active (C.state i).queue).length ≤ W)
    (hD : ∀ x∈P,(hostHits G x P).card≤D) :
    P.card-i*(D+1)≤(C.state i).unseen.card ∧
    S.card-(i+W)≤(S∩(C.state i).unseen).card ∧
    (S∩(C.state i).unseen).card≤S.card := by
  refine ⟨?_,C.true_remaining_quota_lower hS i hi W hW,card_le_card inter_subset_left⟩
  have hU : (C.state i).unseen⊆P := by rw [C.population i hi]; exact sdiff_subset
  have hE := C.true_exposed_card_bound hS i hi D hD
  have hE' : P.card-(C.state i).unseen.card ≤ i*(D+1) := hE
  have hC := card_le_card hU
  omega

#print axioms true_coarse_live_rates
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
