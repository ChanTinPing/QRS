module

public import Response.ERLower.MatchingPrice
public import Response.SATGraph.Volume
public import Response.SATGraph.Shannon
public import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Bare ordinary reference for the single pool. The repair-list
orientations contribute a true factor of two per marked pair. -/
open Finset Fintype Equiv Real Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph PairingOrbit

abbrev Untyped (S : Type) := Pairing (id : Unit → Unit) (fun _ : S => ())
abbrev OrdinaryPool (S : Type) [Fintype S] (h : ℕ) :=
  Pairing.Pool (id : Unit → Unit) (fun _ : S => ()) (fun _ => h)

def singleVolume (k h : ℕ) : ℝ := logFact (2*k+h)-logFact h-logFact k-(k:ℝ)*log 2

def singleMarks (k b : ℕ) : ℝ := logMarks k b+(b:ℝ)*log 2

theorem single_pool_volume {S : Type} [Fintype S] (P : Untyped S) :
    log (card (OrdinaryPool S (P.stock ())) : ℝ) = singleVolume (P.roots ()) (P.stock ()) := by
  have he : P.stock=(fun _ => P.stock ()) := by funext s; cases s; rfl
  have h := log_typed (fun _ => rfl) P
  have hc := total_labels (fun _ : S => ())
  have hs := total_slots P
  simp only [Fintype.sum_unique,totalHoles,totalPairs] at hc hs h
  change card S=P.stock ()+2*P.roots () at hs
  have hN : card S=2*P.roots ()+P.stock () := by omega
  change log (card (Pairing.Pool id (fun _ : S => ()) P.stock))=
    logFact (allCount (fun _ : S => ()) ())-
      (logFact (P.stock ())+logFact (P.roots ())+(P.roots ():ℝ)*flipCost id ()) at h
  change allCount (fun _ : S => ()) ()=card S at hc
  unfold singleVolume
  rw [he,hc,hN] at h
  simp only [flipCost,id_eq,ite_true] at h
  linarith

theorem single_mark_volume (k b : ℕ) (hk : b≤k) :
    log (card ((Fin b ↪ Fin k) × (Fin b → Bool)) : ℝ)=singleMarks k b := by
  have hD : (k.descFactorial b:ℝ)≠0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul hD (by positivity),log_pow]
  rfl

def singleBoundary (m b h : ℕ) : ℝ := (b:ℝ)*(h+4*b)/(m+1)

theorem single_volume_gap (m b h : ℕ) :
    singleVolume (m+b+b) h-singleVolume (m+b) h-singleMarks (m+b) b≤singleBoundary m b h := by
  let N := 2*(m+b)+h
  have h₁ := factorial_upper N (2*b)
  have h₂ := factorial_lower m (2*b)
  rw [show N+2*b=2*(m+b+b)+h by unfold N; omega] at h₁
  have hB : singleVolume (m+b+b) h-singleVolume (m+b) h-singleMarks (m+b) b ≤
      2*(b:ℝ)*(log ((2*(m+b+b)+h:ℕ):ℝ) - log ((m+1:ℕ):ℝ) - log 2) := by
    unfold singleVolume singleMarks N at *
    rw [marks_eq _ _ (by omega),Nat.add_sub_cancel]
    rw [show m+2*b=m+b+b by omega] at h₂
    simp only [lf,logFact] at *
    push_cast at *
    linarith
  apply hB.trans
  by_cases hb : b=0
  · simp [hb,singleBoundary]
  have hN : (0:ℝ)<↑(2*(m+b+b)+h:ℕ) := by exact_mod_cast (show 0<2*(m+b+b)+h by omega)
  have hM : (0:ℝ)<↑(m+1:ℕ) := by positivity
  have H : log ((2*(m+b+b)+h:ℕ):ℝ) - log ((m+1:ℕ):ℝ) - log 2 =
      log (((2*(m+b+b)+h:ℕ):ℝ)/(2*((m+1:ℕ):ℝ))) := by
    rw [log_div hN.ne' (by positivity),log_mul (by norm_num) hM.ne']
    ring_nf
  rw [H]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hN (by positivity))) (by positivity)).trans ?_
  unfold singleBoundary
  push_cast
  field_simp
  nlinarith only [(Nat.cast_nonneg b : (0:ℝ)≤b)]

/-- Turning two holes into a pair changes the reference volume by one
simple ratio; this covers a two-unit change in the hole schedule. -/
theorem single_volume_fill_one (k h : ℕ) :
    singleVolume (k+1) h-singleVolume k (h+2) =
      log ((h:ℝ)+1)+log ((h:ℝ)+2)-log ((k:ℝ)+1)-log 2 := by
  unfold singleVolume
  rw [show 2*(k+1)+h=2*k+(h+2) by omega]
  rw [log_nat_succ k,show h+2=h+1+1 by omega,log_nat_succ (h+1),log_nat_succ h]
  push_cast
  ring

/-- Entropy bridge at one fixed block. The two source-to-window true
sampling comparisons remain explicit and have the signs needed for
an upper divergence bound. -/
theorem single_flat_increment {X Y : Type} [Fintype X] [Fintype Y]
    (P : Response.ER.Probe.Law X) (Q : Response.ER.Probe.Law Y)
    (m b h : ℕ) (pin : ℝ) {R A J er ea eb : ℝ}
    (hX : log (card X:ℝ)=singleVolume (m+b) h+pin)
    (hY : log (card Y:ℝ)=singleVolume (m+b+b) h+pin)
    (hR : Response.ER.Profile.entropy P+singleMarks (m+b) b≤R+er)
    (hA : A≤Response.ER.Profile.entropy Q+ea)
    (hRow : R-A≤J+eb) :
    flatCost Q-flatCost P≤J+er+ea+eb+singleBoundary m b h := by
  unfold flatCost
  rw [hX,hY]
  linarith only [single_volume_gap m b h,hR,hA,hRow]

end Response.ERLower

#print axioms Response.ERLower.single_pool_volume
#print axioms Response.ERLower.single_mark_volume
#print axioms Response.ERLower.single_volume_gap
#print axioms Response.ERLower.single_volume_fill_one
#print axioms Response.ERLower.single_flat_increment
