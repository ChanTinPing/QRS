module

public import CriticalQueryColorReshape
public import CriticalQueryActualHistoryChernoff
@[expose] public section

/-!
# Single genuine fixed-size FIFO emission versus independent Poisson bins
This is a finite step bound on the whole vector before accumulating
predictable errors. The age-bin rates may be based on the true hidden
host; no hypergeometric bins are asserted independent.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
noncomputable section

theorem map_comp_law {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (p : FiniteLaw A) (f : A→B) (g : B→C) :
    mapLaw (mapLaw p f) g = mapLaw p (g ∘ f) := by
  apply eqLaw_of_mass
  funext c
  change (∑ b, if g b=c then (∑ a, if f a=b then p.mass a else 0) else 0) =
      ∑ a, if g (f a)=c then p.mass a else 0
  have he (b : B) : (if g b=c then (∑ a, if f a=b then p.mass a else 0) else 0) =
      ∑ a, if f a=b ∧ g b=c then p.mass a else 0 := by
    by_cases h : g b=c <;> simp [h]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : g (f a)=c
  · rw [if_pos ha]
    have hh (b : B) : (f a=b ∧ g b=c) ↔ b=f a := by
      constructor
      · exact fun h => h.1.symm
      · rintro rfl; exact ⟨rfl,ha⟩
    simp [hh]
  · rw [if_neg ha]
    have hh (b : B) : ¬(f a=b ∧ g b=c) := fun h => ha (h.1.symm ▸ h.2)
    simp [hh]

def bitToWindow (W : ℕ) (b : Bool) : Option (Fin (W+2)) := some (if b then 1 else 0)

theorem map_bern_window (q : ℝ) (h0 : 0≤q) (h1 : q≤1) (W : ℕ) :
    mapLaw (bern q h0 h1) (bitToWindow W) = bitWindow q h0 h1 W := by
  apply eqLaw_of_mass
  funext y
  cases y with
  | none => simp [mapLaw,pushMass,bitToWindow,Fintype.sum_bool,bitWindow]
  | some k =>
    have h0k : (0 : Fin (W+2))=k ↔ k.val=0 := by
      rw [Fin.ext_iff,Fin.val_zero,eq_comm]
    have h1k : (1 : Fin (W+2))=k ↔ k.val=1 := by
      rw [Fin.ext_iff,Fin.val_one,eq_comm]
    unfold mapLaw pushMass bitWindow
    simp only [Fintype.sum_bool,bitToWindow, Bool.false_eq_true, if_false,if_true,
      Option.some.injEq,bern,h0k,h1k]
    by_cases hk0 : k.val=0
    · simp [hk0]
    · by_cases hk1 : k.val=1 <;> simp [hk0,hk1]

def markedEval {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ} (c : Fin M→I)
    (W : ℕ) (x : Path Bool M) : I→Option (Fin (W+2)) :=
  outputColors _ W (reshape _ (colorBuckets c) (mapPath (bitToWindow W) M x))

def bucketSize {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ} (c : Fin M→I) (i : I) :=
  Fintype.card {j : Fin M // c j=i}

theorem bucketSize_sum {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (c : Fin M→I) : (∑ i, bucketSize c i) = M := by
  have h := Fintype.card_congr (colorBuckets c)
  rw [Fintype.card_fin,Fintype.card_sigma] at h
  simpa [bucketSize] using h.symm

theorem independent_markedEval {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℕ} (c : Fin M→I) (q : ℝ) (h0 : 0<q) (h1 : q<1) (W : ℕ) :
    mapLaw (iid q h0.le h1.le M) (markedEval c W) =
      mapLaw (siteBitTapes (bucketSize c) q h0 h1 W) (outputColors _ W) := by
  let p := bern q h0.le h1.le
  let a := bitToWindow W
  let z : FiniteLaw (Option (Fin (W+2))) := bitWindow q h0.le h1.le W
  let β := bucketSize c
  have h0m : mapLaw (iid q h0.le h1.le M) (mapPath a M) = constantTape z M := by
    apply eqLaw_of_mass
    change pushMass (mapPath a M) (pathLaw (fun _ => p) [] M).mass = _
    exact constant_marginal_tape (fun _ => p) a z (fun _ => congrArg FiniteLaw.mass
      (map_bern_window q h0.le h1.le W)) [] M
  have h1m := reshape_constantTape z β (colorBuckets c)
  change mapLaw (iid q h0.le h1.le M)
    (outputColors β W ∘ reshape β (colorBuckets c) ∘ mapPath a M) = _
  rw [← map_comp_law,← map_comp_law,h0m,h1m]
  rfl

theorem real_marked_batch_Hsq {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (U : Finset V) (k : ℕ) (xs : List V) (hn : xs.Nodup)
    (hu : ∀ x ∈ xs, x ∈ U) (hm : xs.length<U.card) (hk : k+1<U.card)
    (c : Fin xs.length→I) (W : ℕ) :
    let q : ℝ := ((k:ℝ)+1)/U.card
    hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval c W))
      (poiColors (fun i => bucketSize c i*q) (fun _ => by positivity) W) ≤
      4*((xs.length : ℝ)/((U.card : ℝ)-xs.length)) + 2*xs.length*q^2 := by
  dsimp only
  let q : ℝ := ((k:ℝ)+1)/U.card
  have hU : (0:ℝ)<U.card := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h0 : 0<q := by dsimp [q]; positivity
  have h1 : q<1 := (div_lt_one hU).mpr (by exact_mod_cast hk)
  let P := bitsLaw U (k+1) xs hk.le
  let R := iid q h0.le h1.le xs.length
  let f := markedEval c W
  let Q := poiColors (fun i => bucketSize c i*q) (fun _ => by positivity) W
  change hsq (mapLaw P f) Q ≤ 4*((xs.length:ℝ)/((U.card:ℝ)-xs.length))+2*xs.length*q^2
  have hA : hsq (mapLaw P f) (mapLaw R f) ≤
      2*((xs.length:ℝ)/((U.card:ℝ)-xs.length)) :=
    (hsq_mapLaw P R f).trans (hsq_le_twice_eventTV P R _
      (bitsLaw_tv_to_iid U k xs hn hu hm hk))
  have hB : hsq (mapLaw R f) Q ≤ (xs.length:ℝ)*q^2 := by
    have h := colored_poissonization_hsq (bucketSize c) q h0 h1 W
    rw [← Nat.cast_sum,bucketSize_sum] at h
    dsimp [R,Q,f]
    rw [independent_markedEval]
    exact h
  exact (hsq_triangle_sq _ (mapLaw R f) _).trans (by linarith)

#print axioms independent_markedEval
#print axioms real_marked_batch_Hsq
end
end JSP960.CriticalQuery.Poissonization
