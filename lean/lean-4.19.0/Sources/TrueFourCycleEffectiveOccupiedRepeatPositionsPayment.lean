module

public import TrueFourCycleEffectiveOccupiedRepeatPairFold
public import TrueFourCycleEffectiveOccupiedClosedRepeatScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1400000 in
theorem effective_occupied_repeat_positions_payment (ord : X→Bool) (W : X→Matrix I I ℝ)
    (K r i j : ℕ) (xs : List X) (C : X)
    {p q d : ℝ} (hp : 1≤p) (hq : 0≤q) (hd : 0≤d)
    (hij : i+j≤xs.length) (hj : 0<j) (hLen : 2*((r+1)*K)≤xs.length+1)
    (hBad : ((xs++[C]).filter (fun x=>!ord x)).length≤r)
    (hRow : ∀ x∈xs++[C],∀ i,rowAbs (W x) i≤p)
    (hCol : ∀ x∈xs++[C],∀ j,columnAbs (W x) j≤p)
    (hE : ∀ x∈xs++[C],∀ i j,|W x i j|≤q)
    (hFlat : ∀ ws : List X,ws.length=K → (∀ x∈ws,ord x=true) → ∀ i j,|(ws.map W).prod i j|≤d) :
    |∑ u,∑ v,∑ x,W C v u*effectiveWalkRepeatPair (xs.map W) i j x u v|≤
      (Fintype.card I:ℝ)*d*q*p^(xs.length+1) := by
  let A := xs.take i
  let L := (xs.drop i).take j
  let B := (xs.drop i).drop j
  have hSplit : A++L++B=xs := by
    unfold A L B
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hL : L≠[] := by
    intro he
    have h' : L.length=j := by
      unfold L
      rw [List.length_take,List.length_drop,min_eq_left (by omega)]
    rw [he,List.length_nil] at h'
    omega
  have hTot : L.length+(B++[C]++A).length=xs.length+1 := by
    have h := congrArg List.length hSplit
    simp only [List.length_append] at h ⊢
    simp
    omega
  have hAllBad : ((A++L++B++[C]).filter (fun x=>!ord x)).length≤r := by
    rw [hSplit]
    exact hBad
  have hBadL : (L.filter (fun x=>!ord x)).length≤r := by
    simp only [List.filter_append,List.length_append] at hAllBad
    omega
  have hBadO : ((B++[C]++A).filter (fun x=>!ord x)).length≤r := by
    simp only [List.filter_append,List.length_append] at hAllBad ⊢
    omega
  have hMem (x : X) : x∈L++B++[C]++A ↔ x∈xs++[C] := by
    rw [←hSplit]
    simp only [List.mem_append,or_assoc,or_comm,or_left_comm]
  have hPay := effective_occupied_repeated_word_with_long_arc ord W K r A L B C hp hq hd hL
    (by rw [hTot]; exact hLen) hBadL hBadO (fun x hx=>hRow x ((hMem x).mp hx))
    (fun x hx=>hCol x ((hMem x).mp hx)) (fun x hx=>hE x ((hMem x).mp hx)) hFlat
  have hMap : i+j≤(xs.map W).length := by simpa only [List.length_map] using hij
  simp_rw [effective_walk_repeat_pair_factor (xs.map W) i j hMap,←List.map_drop,←List.map_take]
  rw [hTot] at hPay
  refine le_trans (le_of_eq ?_) hPay
  congr 1
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>Finset.sum_congr rfl fun x _=>?_
  ring

#print axioms effective_occupied_repeat_positions_payment
end
end JSP960.TrueFourCycle

