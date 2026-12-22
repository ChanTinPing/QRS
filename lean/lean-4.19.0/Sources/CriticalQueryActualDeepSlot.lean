module

public import CriticalQueryTrueCappedArchive
@[expose] public section

/-! Same-path signed bin bound for a physical pop whose cohort has gone
through at least the chosen number of mixing generations. The number of
windows charged is the number of occupied rank bins, not the alphabet size. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

theorem actual_true_deep_slot_error
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (r : ℕ) (hr : r≤P.card)
    (K : ℕ) (hKr : K≤r) (S : Finset V) (tr : Path (Arrival (V:=V)) K)
    (hJ : 0<(jointSampleCanonical G P r hr K).mass (S,tr))
    (hPos : 0<(canonicalPathLaw G (initCanonical P r hr) K []).mass tr)
    (C : TrueChronology G P S K)
    (hAlign : ∀ i : Fin K,C.state i.val=(truePathCursor G (initCanonical P r hr) K tr i.val).state)
    (W J B M s : ℕ) (hWJ : W≤(J+1)*B) (hB : 0<B)
    (hW : ∀ i≤K,(active (C.state i).queue).length≤W)
    (hM : ∀ x∈P,(hostHits G x S).card≤M)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hGood : ∀ i : Fin K,good (pathReadAt K [] tr i).1)
    (p ξ ω : ℝ) (φ : V→ℝ) (hφnorm : 0<hostDot φ φ) (hω : 0≤ω)
    (hφ : ∀ x,hostStep G p φ x=ξ*φ x)
    (hcontract : ∀ f,hostDot f φ=0→euclid (hostStep G p f)≤ω*euclid f)
    (b d L D δ η : ℝ) (hb : 0≤b) (hd : 0≤d) (hL : 0≤L)
    (hD : 0≤D) (hδ : 0≤δ) (hδ1 : δ≤1) (hη : 0≤η) (hη1 : η≤1/2)
    (hDiag : ∀ x,|degreeReal G x-D|≤δ*D) (hNear : ∀ x,|φ x-1|≤η)
    (hRows : ∀ y j, j < s+1 → ∀ z,|(hostStep G p)^[j] (codegreeResidual G φ y) z|≤b)
    (hDrift : ∀ i : Fin K,signedCursorDrift G (truePathCursor G (initCanonical P r hr) K tr i.val) p b≤d)
    (hStat : ∀ y j, j < s+1 → ∀ off len, len ≤ W → off+len ≤ K →
      |intervalScalar (innovationOnPath
        (predictableScore G ((hostStep G p)^[j] (codegreeResidual G φ y)) (canonicalSchedule G (initCanonical P r hr)) good)
        K [] tr) off len|≤L)
    (i : Fin K) (hDeep : s+1≤(C.state i.val).queue.generation) :
    let N := (Fintype.card V:ℝ)
    let E := (s+1)*(L+(W:ℝ)*d+(M:ℝ)*b)+(W:ℝ)*(ω^(s+1)*(√N*b))
    let μ := (24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/N
    visibleRowSlotError G J B (D^2/N) (truePathCursor G (initCanonical P r hr) K tr i.val) ≤
      8*E*(((W+B-1)/B:ℕ):ℝ)+μ*(W:ℝ) := by
  classical
  dsimp only
  let T := initCanonical P r hr
  let U := canonicalHistory G T (pathReadAt K [] tr i).1
  let N : ℝ := Fintype.card V
  let E := (s+1)*(L+(W:ℝ)*d+(M:ℝ)*b)+(W:ℝ)*(ω^(s+1)*(√N*b))
  let μ := (24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/N
  have hE : 0≤E := by dsimp [E]; positivity
  have hU : truePathCursor G T K tr i.val=U := by simp only [truePathCursor,dite_eq_left i.isLt,U]
  have hSame := hAlign i
  rw [hU] at hSame
  have hCurW : (active U.state.queue).length≤W := hSame ▸ hW i.val i.isLt.le
  rw [hU]
  cases hCurrent : U.state.queue.current with
  | nil =>
    change visibleRowSlotError G J B (D^2/N) U≤8*E*(((W+B-1)/B:ℕ):ℝ)+μ*W
    simp only [visibleRowSlotError,hCurrent]
    dsimp only [μ]; positivity
  | cons x old =>
    let A := old++U.state.queue.next
    let bins := occupiedRankBins J B A.length
    let T' := takeTape K i.val i.isLt.le tr
    obtain ⟨book,hTape,hCap,hBirth⟩ := true_same_sample_capped_book_at_preread G P r hr K hKr S tr
      hJ C hAlign W M hW hM i
    have hBook : s+1≤book.history.length := by
      rw [book.depth,←hSame]
      exact hDeep
    have hWidth : A.length≤W := by
      simp only [active,hCurrent,List.cons_append,List.length_cons] at hCurW
      exact (Nat.le_succ A.length).trans hCurW
    have hFit : A.length≤(J+1)*B := hWidth.trans hWJ
    have hNd : A.Nodup := by
      have hSS := (joint_sample_positive_is_eager G P r hr K hKr S tr hJ).1
      have hInv := C.invariant (mem_powersetCard.mp hSS).1 i.val i.isLt.le
      rw [hSame] at hInv
      have hNodup := hInv.1
      simp only [active,hCurrent,List.cons_append,List.nodup_cons] at hNodup
      exact hNodup.2
    let len : Fin (J+1)→ℕ := fun _=>B
    let off : Fin (J+1)→ℕ := fun j=>j.val*B
    have hSum : (∑ j∈bins,((segment A (off j) (len j)).length:ℝ))≤W := by
      have hA := rankBinParts_total B hB A hNd hFit
      have h' : (∑ j∈bins,((rankBinPart B A j).length:ℝ))≤
          ∑ j : Fin (J+1),((rankBinPart B A j).length:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ bins) (fun _ _ _=>Nat.cast_nonneg _)
      exact h'.trans (by exact_mod_cast hA.trans_le hWidth)
    have hGood' (j : Fin i.val) : good (pathReadAt i.val [] T' j).1 := by
      rw [time_read_of_takeTape K i.val i.isLt.le [] tr j]
      exact hGood _
    have hD' (j : Fin i.val) :
        signedCursorDrift G (canonicalHistory G T (pathReadAt i.val [] T' j).1) p b≤d := by
      rw [time_read_of_takeTape K i.val i.isLt.le [] tr j]
      let v : Fin K := ⟨j.val,j.isLt.trans_le i.isLt.le⟩
      have hv := hDrift v
      rwa [truePathCursor,dite_eq_left v.isLt] at hv
    have hS' (k : ℕ) (hk : k<s+1) (o l : ℕ) (hl : (l:ℝ)≤W) (hEnd : o+l≤ i.val) :
        |intervalScalar (innovationOnPath
          (predictableScore G ((hostStep G p)^[k] (codegreeResidual G φ x)) (canonicalSchedule G T) good)
          i.val [] T') o l|≤L := by
      rw [interval_scalar_of_takeTape _ K i.val i.isLt.le [] tr o l hEnd]
      exact hStat x k hk o l (Nat.cast_le.mp hl) (hEnd.trans i.isLt.le)
    have hiPos := positive_canonical_prefix G T K i.val i.isLt.le [] tr hPos
    have hR := actual_canonical_binned_rate_bound G T i.val T' hiPos good hGood' U.state.queue book hTape
      x old hCurrent p ξ ω φ x hφnorm hω hφ hcontract s M W hBook hCap b d L D δ η hb hd hL
      hD hδ hδ1 hη hη1 hDiag hNear (fun j hj=>hRows x j hj) hBirth hD' hS' bins off len hSum
    dsimp only at hR
    have hEq : rankSlotDeviation G x (rankBinPart (J:=J) B A) (D^2/N)=
        ∑ j∈bins, |weight (fun y=>codegreeOff G y x) (segment A (off j) (len j))-
          (D^2/N)*(segment A (off j) (len j)).length| := by
      unfold rankSlotDeviation
      rw [show bins=univ.filter (fun j : Fin (J+1)=>j.val*B<A.length) from rfl,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : j.val*B<A.length
      · simp only [ite_eq_left h,rankBinPart,off,len]
      · have h0 : (rankBinPart B A j)=[] := rankBinPart_empty_if_unoccupied B A j (by simp [occupiedRankBins,h])
        simp only [ite_eq_right h,h0,weight,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    have hBins : (bins.card:ℝ)≤(((W+B-1)/B:ℕ):ℝ) := by
      apply Nat.cast_le.mpr
      exact (occupiedRankBins_count J B A.length hB).trans
        (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hWidth B) 1))
    change visibleRowSlotError G J B (D^2/N) U≤8*E*(((W+B-1)/B:ℕ):ℝ)+μ*W
    simp only [visibleRowSlotError,hCurrent]
    rw [show old++U.state.queue.next=A from rfl,hEq]
    apply hR.trans
    change 8*E*(bins.card:ℝ)+μ*W≤8*E*(((W+B-1)/B:ℕ):ℝ)+μ*W
    exact add_le_add_left (mul_le_mul_of_nonneg_left hBins (by positivity)) _

#print axioms actual_true_deep_slot_error
end
end JSP960.CriticalQuery.Predictable
