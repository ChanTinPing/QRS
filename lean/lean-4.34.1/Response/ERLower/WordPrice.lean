module

public import Response.ER.Histogram
public import Response.ERLower.MatchingPrice
@[expose] public section

/-! Conditioning on public types does not make stars of different types
identical. Their product likelihood is charged against the actual joint
histogram and the actual type-indexed word probabilities. -/

open Real Finset Fintype Response.ER Response.ER.Profile Response.Regular
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower

variable {V T W : Type} [Fintype V] [Fintype T] [Fintype W]

def wordMass (p : T → Probe.Law W) (type : V → T) (obs : V → W) : ℝ :=
  ∏ v, (p (type v)).w (obs v)

theorem word_log_exact (p : T → Probe.Law W) (type : V → T) (obs : V → W)
    (h : ∀ v,0<(p (type v)).w (obs v)) :
    log (wordMass p type obs) =
      ∑ q : T × W, (histogram (fun v => (type v,obs v)) q:ℝ) * log ((p q.1).w q.2) := by
  rw [wordMass, Real.log_prod (fun v _ => (h v).ne')]
  simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

def wordEntropy (p : T → Probe.Law W) (r : Probe.Law T) : ℝ :=
  -∑ q : T × W, (r.w q.1 * (p q.1).w q.2) * log ((p q.1).w q.2)

theorem word_log_price (p : T → Probe.Law W) (r : Probe.Law T)
    (type : V → T) (obs : V → W) (h : ∀ v, 0 < (p (type v)).w (obs v)) :
    |log (wordMass p type obs) + (card V:ℝ)*wordEntropy p r| ≤
      ∑ q : T × W, |(histogram (fun v => (type v,obs v)) q : ℝ) -
        (card V:ℝ)*r.w q.1*(p q.1).w q.2| * |log ((p q.1).w q.2)| := by
  rw [word_log_exact p type obs h]
  have he : (∑ q : T × W, (histogram (fun v => (type v,obs v)) q:ℝ) * log ((p q.1).w q.2)) +
      (card V:ℝ)*wordEntropy p r =
        ∑ q : T × W, ((histogram (fun v => (type v,obs v)) q:ℝ) -
          (card V:ℝ)*r.w q.1*(p q.1).w q.2) * log ((p q.1).w q.2) := by
    unfold wordEntropy
    rw [mul_neg, ← sub_eq_add_neg, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  simp only [← abs_mul]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Conditional likelihood of the true fixed word and its compatible
physical matching. The stock is determined by word and matching; its
target request probability is a single scalar, not a sum over virtual
bookkeeping orientations. `pin` is the actual pin likelihood ratio. -/
def wordMatchingOdds {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}
    (P : Response.SATGraph.Pairing rev w)
    (p : T → Probe.Law W) (type : V → T) (obs : V → W) (request supply pin : ℝ) :=
    wordMass p type obs * (request/supply) * pin *
      ((card (Response.SATGraph.Pairing.Pool (id : Unit → Unit) (fun _ : S => ())
        (PairingOrbit.forget P).stock):ℝ) /
       card (Response.SATGraph.Pairing.Pool rev w P.stock))

theorem word_matching_price {S A : Type*} [Fintype S] [Fintype A] {w : S → A} {rev : A → A}
    (hr : Function.Involutive rev) (P : Response.SATGraph.Pairing rev w)
    (p : T → Probe.Law W) (r : Probe.Law T)
    (type : V → T) (obs : V → W) (h : ∀ v,0<(p (type v)).w (obs v))
    {request supply pin pinPrice err : ℝ} (hq : request ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < supply) (hp : 0 ≤ pin) (hp' : pin ≤ exp pinPrice)
    (he : (∑ q : T × W, |(histogram (fun v => (type v,obs v)) q : ℝ) -
        (card V:ℝ)*r.w q.1*(p q.1).w q.2| * |log ((p q.1).w q.2)|) ≤ err) :
    wordMatchingOdds P p type obs request supply pin ≤
      exp (-(card V:ℝ)*wordEntropy p r + err - log supply + pinPrice +
        PairingOrbit.countEntropy (PairingOrbit.allCount w)/2 +
        ((PairingOrbit.totalHoles P:ℝ)/2 + 2*(card A:ℝ)+1)*(1+log ((card S:ℝ)+1))) := by
  let U : ℝ := card (Response.SATGraph.Pairing.Pool (id : Unit → Unit) (fun _ : S => ())
    (PairingOrbit.forget P).stock)
  let K : ℝ := card (Response.SATGraph.Pairing.Pool rev w P.stock)
  let B : ℝ := PairingOrbit.countEntropy (PairingOrbit.allCount w)/2 +
        ((PairingOrbit.totalHoles P:ℝ)/2+2*(card A:ℝ)+1)*(1+log ((card S:ℝ)+1))
  have Upos : 0 < U := by
    change (0:ℝ) < card (Response.SATGraph.Pairing.Pool (id : Unit → Unit) (fun _ : S => ())
      (PairingOrbit.forget P).stock)
    have hU : Nonempty (Response.SATGraph.Pairing.Pool (id : Unit → Unit) (fun _ : S => ())
      (PairingOrbit.forget P).stock) := ⟨⟨PairingOrbit.forget P,rfl⟩⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr hU)
  have Kpos : 0 < K := by
    change (0:ℝ) < card (Response.SATGraph.Pairing.Pool rev w P.stock)
    have hK : Nonempty (Response.SATGraph.Pairing.Pool rev w P.stock) := ⟨⟨P,rfl⟩⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr hK)
  have hW : wordMass p type obs ≤ exp (-(card V:ℝ)*wordEntropy p r + err) := by
    have hpos : 0 < wordMass p type obs := Finset.prod_pos (fun v _ => h v)
    have hw := (le_abs_self (log (wordMass p type obs)+(card V:ℝ)*wordEntropy p r)).trans
      ((word_log_price p r type obs h).trans he)
    rw [← exp_log hpos, exp_le_exp]
    linarith
  have hK : U/K ≤ exp B := by
    rw [← exp_log (div_pos Upos Kpos), exp_le_exp, log_div Upos.ne' Kpos.ne']
    exact PairingOrbit.matching_log_price hr P
  change wordMass p type obs * (request/supply) * pin * (U/K) ≤ _
  calc
    _ ≤ exp (-(card V:ℝ)*wordEntropy p r + err) * exp (-log supply) * exp pinPrice * exp B := by
      have hQ : request / supply ≤ exp (-log supply) := by
        rw [exp_neg,exp_log hs,← one_div]
        exact div_le_div_of_nonneg_right hq.2 hs.le
      have hQ' := div_nonneg hq.1 hs.le
      have hM : 0 ≤ wordMass p type obs := Finset.prod_nonneg (fun v _ => (h v).le)
      have hR := div_nonneg Upos.le Kpos.le
      gcongr
    _ = _ := by
      simp only [← exp_add,B]
      congr 1
      ring

end Response.ERLower

#print axioms Response.ERLower.word_log_exact
#print axioms Response.ERLower.word_log_price
#print axioms Response.ERLower.word_matching_price
