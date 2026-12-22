module

public import CriticalQueryActualLateRootGeometry
public import CriticalQueryActualLateTallyTelescope
public import CriticalQueryActualLateRegularRoom
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_root_safety_on_support
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hRoot : literalRootSafety G (orderedFineCursor G T W h).state)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    literalRootSafety G (orderedFineCursor G T W (finalHistory n h w)).state := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h with
  | zero => exact hRoot
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) w.1.1 ha
    have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h w.1.1
      hi.1 hA hLen Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    have hs := physical_late_positive_admissible_step G T W 0 _ h w.1.1 w.1.2 hF hz
    have hR := literal_root_safety_physical_step G W _ _ _ _ hs hRoot hi.1.unseen
    exact ih (w.1::h) w.2 hi' hTail hR hw2

theorem actual_late_root_safety_initial
    (G : SimpleGraph V) [DecidableRel G.Adj] (r W : ℕ) (hr : r≤(univ : Finset V).card) :
    literalRootSafety G (orderedFineCursor G (initCanonical univ r hr) W []).state := by
  change literalRootSafety G (initialState univ)
  simp [literalRootSafety,initialState]

theorem actual_late_retained_fresh_rate_debt
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D : ℝ) (hD : 0<D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x y : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hGen : 2≤(orderedFineCursor G T W h).state.queue.generation)
    (hxy : x≠y)
    (hInv : literalLatePhysicalInvariant G Wh T W d h)
    (hRoot : literalRootSafety G (orderedFineCursor G T W h).state)
    (hK : h.length≤Wh.K)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ)) :
    let S := orderedFineCursor G T W h
    let B := hostHits G x S.state.unseen
    |((B∩neighbors G y).card:ℝ)/B.card-codegreeOff G x y/D|≤
      (4/D)*(∑ z∈S.state.processed,(tripleCodegree G x y z:ℝ))+
        (4*(Wh.B:ℝ)/D^2)*(|degreeReal G x-D|+((Wh.K*Wh.B+Wh.K:ℕ):ℝ)) := by
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  let m : ℝ := B.card
  let f : ℝ := (B∩neighbors G y).card
  let c : ℝ := (neighbors G x∩neighbors G y).card
  let U := ∑ z∈S.state.processed,(tripleCodegree G x y z:ℝ)
  let L : ℝ := (Wh.K*Wh.B+Wh.K:ℕ)
  have hm : 0<m := by change D/4≤m at hRoom; linarith
  have hNC : codegreeOff G x y=c := by
    have he : hostHits G x (neighbors G y)=neighbors G x∩neighbors G y := by
      ext v
      simp [hostHits,neighbors,and_comm]
    rw [codegreeOff,ite_eq_right hxy,he]
  have hcB : c≤(Wh.B:ℝ) := hNC ▸ Wh.codegrees x y hxy
  have hroot := literal_root_exclusion_of_deep_parent G S.state x y xs hNow hGen hRoot
  have hLoss := exact_fresh_codegree_loss G S.state.processed S.state.roots x y hroot
  dsimp only at hLoss
  rw [←hInv.1.unseen] at hLoss
  change c-f≤U at hLoss
  have hSub : B⊆neighbors G x := filter_subset_filter _ (subset_univ _)
  have hfc : f≤c := Nat.cast_le.mpr (card_le_card (inter_subset_inter hSub Subset.rfl))
  have hf : 0≤f := by dsimp [f]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have hU : 0≤U := sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hdeg : m≤degreeReal G x := Nat.cast_le.mpr (card_le_card hSub)
  have hxA : x∈oldActive S.state := by
    have he : S.state.queue.current=x::xs := hNow
    simp [oldActive,active,he]
  have hx : x∉S.state.processed := fun he=>disjoint_left.mp hInv.1.live.2.2.2.1 hxA he
  have hRaw := deterministic_full_host_fresh_debt G S.state.processed S.state.roots x hx Wh.B Wh.codegrees
  rw [←hInv.1.unseen] at hRaw
  have hBudget : degreeReal G x≤m+L := by
    have hh : (neighbors G x).card≤B.card+(Wh.K*Wh.B+Wh.K) := by
      change (neighbors G x).card≤B.card+S.state.processed.card*Wh.B+S.state.roots.card at hRaw
      have hS : S.state.processed.card≤Wh.K := hInv.1.proc.trans hK
      have hR : S.state.roots.card≤Wh.K := hInv.1.roots.trans hK
      have hMul := Nat.mul_le_mul_right Wh.B hS
      omega
    change ((neighbors G x).card:ℝ)≤(B.card:ℝ)+((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
    exact_mod_cast hh
  have hAbs : |D-m|≤|degreeReal G x-D|+L := by
    have hT := abs_sub_le D (degreeReal G x) m
    rw [abs_sub_comm D (degreeReal G x),abs_of_nonneg (sub_nonneg.mpr hdeg)] at hT
    exact hT.trans (add_le_add_right (by linarith only [hBudget]) _)
  have hRate := exact_fresh_to_raw_rate c f D m hf hfc hD hm
  have hFrac : 1/m≤4/D := by
    rw [div_le_div_iff₀ hm hD]
    change D/4≤m at hRoom
    linarith
  have hInvDen : 1/(D*m)≤4/D^2 := by
    rw [div_le_div_iff₀ (mul_pos hD hm) (sq_pos_of_pos hD)]
    change D/4≤m at hRoom
    nlinarith only [mul_le_mul_of_nonneg_right hRoom hD.le]
  have hBound := (div_le_div_of_nonneg_right hLoss hm.le).trans
    (show U/m≤(4/D)*U by rw [div_eq_inv_mul,←one_div]; exact mul_le_mul_of_nonneg_right hFrac hU)
  have hAbs0 : 0≤|degreeReal G x-D|+L := by dsimp [L]; positivity
  have hProd := mul_le_mul hcB hAbs (abs_nonneg _) (Nat.cast_nonneg _)
  have hP' := mul_le_mul hInvDen hProd (mul_nonneg hc (abs_nonneg _)) (by positivity : 0≤4/D^2)
  dsimp only
  rw [hNC]
  change |f/m-c/D|≤(4/D)*U+(4*(Wh.B:ℝ)/D^2)*(|degreeReal G x-D|+L)
  apply hRate.trans
  apply add_le_add hBound
  exact (show c*|D-m|/(D*m)=(1/(D*m))*(c*|D-m|) by ring).le.trans
    (hP'.trans_eq (by ring))

#print axioms actual_late_retained_fresh_rate_debt
end
end JSP960.CriticalQuery.FixedSample
