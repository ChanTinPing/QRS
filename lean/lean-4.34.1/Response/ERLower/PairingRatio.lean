module

public import Response.ERLower.CountEntropy
@[expose] public section

/-! The same physical partial matching, with or without its socket symbols.
Catalogue counts are exact for arbitrary finite type alphabets and include
self-reversing symbols. -/

open Real Finset Fintype Equiv
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower.PairingOrbit
open Response.SATGraph

variable {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}

def allCount (w : S → A) (s : A) : ℕ := card (Fibre w s)
def matchedCount (P : Pairing rev w) (s : A) : ℕ := P.roots s + P.roots (rev s)
def totalHoles (P : Pairing rev w) : ℕ := ∑ s,P.stock s
def totalPairs (P : Pairing rev w) : ℕ := ∑ s,P.roots s

theorem total_labels (w : S → A) : ∑ s,allCount w s = card S := by
  unfold allCount
  rw [← Fintype.card_sigma]
  exact card_congr (sigmaFiberEquiv w)

theorem total_slots (P : Pairing rev w) :
    card S = totalHoles P + 2 * totalPairs P := by
  rw [← card_congr P.layout,Fintype.card_sigma]
  simp only [card_sum,card_prod,card_bool,Finset.sum_add_distrib,totalHoles,totalPairs,
    Pairing.stock,Pairing.roots]
  rw [← Finset.sum_mul,Nat.mul_comm 2]

def forget (P : Pairing rev w) : Pairing (id : Unit → Unit) (fun _ : S => ()) where
  adj := P.adj
  symm := P.symm
  loopless := P.loopless
  unique := P.unique
  typed := fun _ => rfl

def holeLayout (P : Pairing rev w) : (Σ s,P.Supply s) ≃ {x // P.Hole x} :=
  { toFun := fun z => ⟨z.2.val,z.2.property.2⟩
    invFun := fun z => ⟨w z.val,⟨z.val,rfl,z.property⟩⟩
    left_inv := by
      rintro ⟨s,⟨x,hx,h⟩⟩
      subst s
      rfl
    right_inv := fun _ => rfl }

theorem forget_holes (P : Pairing rev w) :
    totalHoles (forget P) = totalHoles P := by
  calc
    totalHoles (forget P) = card (Σ s,(forget P).Supply s) := by
      unfold totalHoles Pairing.stock
      convert (Fintype.card_sigma (α:=(forget P).Supply)).symm using 1
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (@Fintype.card ((forget P).Supply a)) (Subsingleton.elim _ _)
    _ = card (Σ s,P.Supply s) := card_congr ((holeLayout (forget P)).trans (holeLayout P).symm)
    _ = totalHoles P := by
      unfold totalHoles Pairing.stock
      exact Fintype.card_sigma

theorem forget_pairs (P : Pairing rev w) :
    totalPairs (forget P) = totalPairs P := by
  have h := total_slots (forget P)
  rw [forget_holes] at h
  have h' := total_slots P
  omega

theorem total_matched (hr : Function.Involutive rev) (P : Pairing rev w) :
    ∑ s,matchedCount P s = 2*totalPairs P := by
  unfold matchedCount totalPairs
  let e : A ≃ A := ⟨rev,rev,hr,hr⟩
  have he : (∑ s,P.roots (rev s)) = ∑ s,P.roots s := e.sum_comp _
  rw [Finset.sum_add_distrib,he]
  omega

theorem matched_le (hr : Function.Involutive rev) (P : Pairing rev w) (s : A) :
    matchedCount P s ≤ allCount w s := by
  have h := P.accounting hr s
  change P.roots s + P.roots (rev s) ≤ card {x // w x = s}
  omega

theorem xlog_double (n : ℕ) :
    xlog (n+n) = 2 * (xlog n + (n:ℝ)*log 2) := by
  by_cases he : n = 0
  · simp [he,xlog]
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero he
  unfold xlog
  push_cast
  rw [show (n:ℝ)+n = 2*n by ring, log_mul (by norm_num) hp.ne']
  ring

def flipCost (rev : A → A) (s : A) : ℝ := if rev s=s then log 2 else 0

theorem split_orbit (hr : Function.Involutive rev) (P : Pairing rev w) (s : A) :
    let g := fun t => xlog (P.roots t) + (P.roots t : ℝ) * flipCost rev t
    g s + g (rev s) = xlog (matchedCount P s) := by
  change xlog (P.roots s) + (P.roots s:ℝ)*flipCost rev s +
    (xlog (P.roots (rev s))+(P.roots (rev s):ℝ)*flipCost rev (rev s)) =
      xlog (P.roots s+P.roots (rev s))
  by_cases he : rev s=s
  · simp only [he,flipCost,ite_true,xlog_double]
    ring
  have hn : rev (rev s) ≠ rev s := by rw [hr]; exact Ne.symm he
  simp only [flipCost,ite_eq_right he,ite_eq_right hn,mul_zero,add_zero]
  rcases lt_or_gt_of_ne (fun e => he ((equivFin A).injective e)) with h|h
  · simp [P.no_larger (s:=s) h,xlog]
  · have h' : equivFin A (rev (rev s)) < equivFin A (rev s) := by rw [hr]; exact h
    simp [P.no_larger (s:=rev s) h',xlog]

theorem paired_xlog (hr : Function.Involutive rev) (P : Pairing rev w) :
    ∑ s,(xlog (P.roots s) + (P.roots s:ℝ)*flipCost rev s) =
      (∑ s,xlog (matchedCount P s))/2 := by
  let g := fun s => xlog (P.roots s)+(P.roots s:ℝ)*flipCost rev s
  change ∑ s,g s = _
  have h : (∑ s,(g s + g (rev s))) = ∑ s,xlog (matchedCount P s) :=
    Finset.sum_congr rfl (fun s _ => split_orbit hr P s)
  let e : A ≃ A := ⟨rev,rev,hr,hr⟩
  have he : (∑ s,g (rev s)) = ∑ s,g s := e.sum_comp g
  rw [Finset.sum_add_distrib,he] at h
  linarith

omit [Fintype A] in
theorem log_flip_nat (s : A) :
    log ((if rev s = s then 2 else 1 : ℕ):ℝ) = flipCost rev s := by
  by_cases he : rev s=s <;> simp [he,flipCost]

theorem log_nat_prod (f : A → ℕ) (hf : ∀ s,0 < f s) :
    log (∏ s,f s : ℕ) = ∑ s,log (f s) := by
  rw [Nat.cast_prod]
  exact Real.log_prod (fun a _ => by exact_mod_cast (hf a).ne')

theorem log_typed (hr : Function.Involutive rev) (P : Pairing rev w) :
    log (card (Pairing.Pool rev w P.stock)) =
      (∑ s, logFact (allCount w s)) -
        ∑ s, (logFact (P.stock s)+logFact (P.roots s)+(P.roots s:ℝ)*flipCost rev s) := by
  have hp : Nonempty (Pairing.Pool rev w P.stock) := ⟨⟨P,rfl⟩⟩
  have h₁ : (0:ℝ) < card (Pairing.Pool rev w P.stock) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hp)
  let f := fun s => (P.stock s).factorial * (P.roots s).factorial *
    (if rev s=s then 2 else 1)^(P.roots s)
  have hf (s : A) : 0 < f s := by
    unfold f
    have hp : 0 < (if rev s=s then 2 else 1 : ℕ) := by split <;> decide
    positivity
  have h₂ : (0:ℝ) < (∏ s,f s : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun s _ => hf s)
  have h := congrArg (fun n : ℕ => log (n:ℝ)) (card_compatible hr P)
  change log ((card (Pairing.Pool rev w P.stock) * ∏ s,f s : ℕ):ℕ) =
    log (∏ s,(allCount w s).factorial : ℕ) at h
  rw [Nat.cast_mul,log_mul h₁.ne' h₂.ne',log_nat_prod f hf,
    log_nat_prod _ (fun _ => Nat.factorial_pos _)] at h
  change log (card (Pairing.Pool rev w P.stock)) + (∑ s, log (f s)) =
    ∑ s, logFact (allCount w s) at h
  have hh (s : A) : log (f s) =
      logFact (P.stock s)+logFact (P.roots s)+(P.roots s:ℝ)*flipCost rev s := by
    unfold f logFact
    have hp : (0:ℝ) < (if rev s=s then 2 else 1 : ℕ) := by split <;> norm_num
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_flip_nat (rev:=rev) s]
  rw [Finset.sum_congr rfl (fun s _ => hh s)] at h
  linarith

end Response.ERLower.PairingOrbit
#print axioms Response.ERLower.PairingOrbit.log_typed
