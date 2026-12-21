module

public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
public import BookPrivateCavityBFLForwardScaling
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

def bflSuffixScale (N p : ℝ) (w : List LadderLetter) : ℝ :=
  N^w.length*p^((w.map LadderLetter.edgeCount).sum)

def bflBoxRadius (η : ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  ((1+η)^m-(1-η)^m)*S

theorem bflRole_choice_product_cast (w : List LadderLetter) (d c : ℕ) :
    ((w.map (choiceFactor d c)).prod:ℝ)=(w.map (realChoiceFactor d c)).prod := by
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,ih]
    cases l <;> rfl

theorem bflSuffixScale_snoc (N p : ℝ) (w : List LadderLetter) (c : LadderLetter) :
    bflSuffixScale N p (w++[c])=(N*p^c.edgeCount)*bflSuffixScale N p w := by
  simp only [bflSuffixScale,List.length_append,List.length_singleton,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,pow_add,pow_one]
  ring

theorem bflRole_abs_recognize_box (η : ℝ) (m : ℕ) (S Y : ℝ)
    (hη : 0≤η) (hη' : η≤1) (hS : 0≤S)
    (hL : (1-η)^m*S≤Y) (hU : Y≤(1+η)^m*S) :
    |Y-S|≤bflBoxRadius η m S := by
  have hl : (1-η)^m≤1 := pow_le_one₀ (sub_nonneg.mpr hη') (by linarith only [hη])
  have hu : 1≤(1+η)^m := one_le_pow₀ (by linarith only [hη])
  have HL := mul_le_mul_of_nonneg_right hl hS
  have HU := mul_le_mul_of_nonneg_right hu hS
  apply abs_le.mpr
  unfold bflBoxRadius
  constructor <;> linarith only [hL,hU,HL,HU]

set_option maxHeartbeats 1800000 in
/-- The physical chronological-fibre bounds with all collisions paid
convert to a quantitative box around the exact deterministic suffix scale. -/
theorem bflRole_interior_fiber_relative (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (f : Fin (s.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+w.length+1≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p η : ℝ) (hp : 0≤p) (hη : 0≤η) (hη' : η≤1)
    (hLd : (1-η)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-η)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+η)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+η)*((N:ℝ)*p^2)) :
    let ht := (ladderRun_good_count s t w hs h).1
    let hl : s.last≤t.last := by rw [(ladderRun_good_count s t w hs h).2.1]; omega
    |bflPrefixFiberCount s t ht hl N a b g f-bflSuffixScale N p w|
       ≤bflBoxRadius η w.length (bflSuffixScale N p w) := by
  have H' := bflRole_interior_fiber_bounds s t w hs h a b g f hf dLo dHi cLo cHi B hB H
  dsimp only at H' ⊢
  simp only [bflRole_choice_product_cast] at H'
  have H'' := real_choice_interval_product w ((N:ℝ)*p) ((N:ℝ)*p^2)
    ((dLo-B:ℕ):ℝ) ((cLo-B:ℕ):ℝ) dHi cHi η hη hη' (by positivity) (by positivity)
    hLd hLc hUd hUc (by positivity) (by positivity)
  rw [real_choice_density_scale] at H''
  exact bflRole_abs_recognize_box η w.length (bflSuffixScale N p w) _ hη hη'
    (by unfold bflSuffixScale; positivity) (H''.1.trans H'.1) (H'.2.trans H''.2)

end JSP960.RemovalTerminalLaw
