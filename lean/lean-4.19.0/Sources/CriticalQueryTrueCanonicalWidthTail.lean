module

public import CriticalQueryWidthEnergy
@[expose] public section

/-! Quantitative active-width and restart-cap tails under the actual
fixed-sample canonical path law. Uniform degree regularity is not used
in this coarse width bound, apart from a deterministic maximum degree. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_width_tail_from_host_second_moment
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r≤(univ : Finset V).card) (K Δ M : ℕ) (hK : 0<K) (hKr : K≤r)
    (hGap : (K+1)*(Δ+1)≤Fintype.card V) (x0 : V) (D B A v L : ℝ)
    (hD : 0≤D) (hB : 0≤B) (hA : 0<A) (hv : 0<v) (hL : 0≤L) (hLR : L≤v*K)
    (hDeg : ∀ x,(hostHits G x univ).card≤Δ)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B) :
    let T := initCanonical (univ : Finset V) r hr
    let P := canonicalPathLaw G T K []
    let N := (Fintype.card V:ℝ)
    let F := (K:ℝ)*((Δ:ℝ)+1)
    let H := N-F
    let u := (r:ℝ)/N
    let Q := (r:ℝ)/H
    let E := intervalThreshold 1 v K L
    let base := Q*√((K:ℝ)*A)+(K:ℝ)*(Q*((K:ℝ)*B+M)+ D*((K:ℝ)+u*F)/H+|u*D-1|)
    let W := 2+4*(E+base)
    (K:ℝ)*D/H≤1/4 → (r:ℝ)*Δ/(H-Δ)≤v →
    probability P (fun tr=>∃ i≤K,
        W<((active (truePathCursor G T K tr i).state.queue).length:ℝ) ∨
        W<((truePathCursor G T K tr i).state.roots.card:ℝ))≤
      2*((K:ℝ)+1)^2*Real.exp (-L)+N*expCoeff ((Δ:ℝ)*u) M+
        (u*(∑ x : V,(degreeReal G x-D)^2))/A := by
  classical
  dsimp only
  intro hCoef hV
  let P0 : Finset V := univ
  let T := initCanonical P0 r hr
  let P := canonicalPathLaw G T K []
  let N : ℝ := Fintype.card V
  let F := (K:ℝ)*((Δ:ℝ)+1)
  let H := N-F
  let u := (r:ℝ)/N
  let Q := (r:ℝ)/H
  let E := intervalThreshold 1 v K L
  let base := Q*√((K:ℝ)*A)+(K:ℝ)*(Q*((K:ℝ)*B+M)+D*((K:ℝ)+u*F)/H+|u*D-1|)
  let W := 2+4*(E+base)
  let good := fun h=>BatchScoreCap G v (canonicalSchedule G T h)
  let energy := fun S : Finset V=>∑ x∈S,(degreeReal G x-D)^2
  let sampleOK := fun tr=>∃ S,0<(jointSampleCanonical G P0 r hr K).mass (S,tr) ∧
    (∀ x∈P0,(S∩hostHits G x P0).card<M) ∧ energy S≤A
  let noiseOK := fun tr=>∀ n≤K,|intervalScalar (innovationOnPath
    (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] tr) 0 n|≤E
  let tooWide := fun tr=>∃ i≤K,
    W<((active (truePathCursor G T K tr i).state.queue).length:ℝ) ∨
    W<((truePathCursor G T K tr i).state.roots.card:ℝ)
  change probability P tooWide≤_
  have hH : (Δ:ℝ)<H := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hGap
    push_cast at h
    dsimp only [H,N,F]
    linarith
  have hGap' : K*(Δ+1)<Fintype.card V := by
    rw [Nat.add_mul,one_mul] at hGap
    omega
  have hNoiseBound : probability P (fun tr=>¬noiseOK tr)≤2*((K:ℝ)+1)^2*Real.exp (-L) := by
    let bad := fun tr : Path (Arrival (V:=V)) K => ∃ (i : Unit) (off len : ℕ),len≤K ∧ off+len≤K ∧ E≤
      |intervalScalar (innovationOnPath
        (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] tr) off len|
    have hmgf := actual_simultaneous_two_sided_windows G (fun (_ : Unit) (_ : V)=>1)
      (canonicalSchedule G T) good 1 v L K one_pos hv hK hL hLR K []
      (fun _ _=>by norm_num) (fun _ h=>h)
    have he : probability P bad=eventMass P bad := by
      unfold probability eventMass
      rw [sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases hz : bad z
      · rw [ite_eq_left hz]
        rw [ite_eq_left (show ∃ (i : Unit) (off len : ℕ), len≤K ∧ off+len≤K ∧ E≤
          |intervalScalar (innovationOnPath
          (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] z) off len| from hz)]
      · rw [ite_eq_right hz]
        rw [ite_eq_right (show ¬∃ (i : Unit) (off len : ℕ), len≤K ∧ off+len≤K ∧ E≤
          |intervalScalar (innovationOnPath
          (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] z) off len| from hz)]
    calc
      _ ≤ probability P bad := probability_mono _ _ _ (fun tr h=>by
        have hn : ∃ n≤K,E < |intervalScalar (innovationOnPath
            (predictableScore G (fun _=>1) (canonicalSchedule G T) good) K [] tr) 0 n| := by
          simpa only [noiseOK,not_forall,exists_prop,not_le] using h
        obtain ⟨n,hK',hn⟩ := hn
        exact ⟨(),0,n,hK',by simpa only [Nat.zero_add] using hK',hn.le⟩)
      _ ≤ _ := by rw [he]; simpa [P,canonicalPathLaw,bad,E] using hmgf
  have hSampleBound : probability P (fun tr=>¬sampleOK tr)≤N*expCoeff ((Δ:ℝ)*u) M+
      (u*(∑ x : V,(degreeReal G x-D)^2))/A := by
    apply (sample_gate_transfers_to_canonical_tape G P0 r hr K hKr
      (fun S=>(∀ x∈P0,(S∩hostHits G x P0).card<M) ∧ energy S≤A)).trans
    have hM := sample_degree_union_tail G P0 r M hr ((Δ:ℝ)*u)
      (fun x _=>by
        unfold P0
        rw [card_univ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hDeg x))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hE := fixed_slice_weighted_energy_tail P0 r hr (fun x=>(degreeReal G x-D)^2)
      (fun x=>sq_nonneg _) A hA
    refine le_trans ?_ (add_le_add hM hE)
    rw [←sliceMean_add]
    apply sliceMean_mono
    intro S
    have hh : (¬∀ x∈P0,(S∩hostHits G x P0).card<M) ↔
        ∃ x∈P0,M≤(S∩hostHits G x P0).card := by simp only [not_forall,not_lt,exists_prop]
    by_cases hg : ∀ x∈P0,(S∩hostHits G x P0).card<M
    · have hn : ¬ (∃ w∈P0,M≤(S∩hostHits G w P0).card) := fun h=>(hh.mpr h) hg
      by_cases hE' : energy S≤A
      · have hh' : ¬¬((∀ x∈P0,(S∩hostHits G x P0).card<M) ∧ energy S≤A) :=
          fun z=>z ⟨hg,hE'⟩
        rw [ite_eq_right hh',ite_eq_right hn,ite_eq_right (show ¬ A < (∑ x∈S,(degreeReal G x-D)^2) from not_lt.mpr hE')]
        exact le_of_eq (by simp)
      · simp [hE',hn,lt_of_not_ge hE',energy]
    · have hn : ∃ w∈P0,M≤(S∩hostHits G w P0).card := hh.mp hg
      by_cases hE' : energy S≤A
      · simp [ite_eq_left hn,hg,hE',not_lt.mpr hE',energy]
      · norm_num [ite_eq_left hn,hg,hE',lt_of_not_ge hE',energy]
  have hIn (tr : Path (Arrival (V:=V)) K) (htr : tooWide tr) : ¬noiseOK tr ∨ ¬sampleOK tr := by
    by_cases hNoise : noiseOK tr
    case neg => exact Or.inl hNoise
    by_cases hOK : sampleOK tr
    case neg => exact Or.inr hOK
    obtain ⟨S,hPos,hMax,hEnergy⟩ := hOK
    obtain ⟨hS,C,hLast,hSame⟩ := true_joint_path_chronology G P0 r hr K hKr S tr hPos
    have hSub := (mem_powersetCard.mp hS).1
    have hSr := (mem_powersetCard.mp hS).2
    have hState (i : ℕ) (hi : i≤K) : C.state i=(truePathCursor G T K tr i).state := by
      by_cases h : i<K
      · rw [truePathCursor,dite_eq_left h]
        exact (hSame ⟨i,h⟩).1
      · have he : i=K := by omega
        rw [he,truePathCursor,dite_eq_right (Nat.lt_irrefl K)]
        exact hLast
    have hQuan (i : Fin K) : (truePathCursor G T K tr i.val).quota=
        (S∩(truePathCursor G T K tr i.val).state.unseen).card := by
      simpa only [truePathCursor,dite_eq_left i.isLt] using (hSame i).2.1
    have hG (i : Fin K) : good (pathReadAt K [] tr i).1 := by
      let U := truePathCursor G T K tr i.val
      have hU : U=canonicalHistory G T (pathReadAt K [] tr i).1 := by simp only [U,truePathCursor,dite_eq_left i.isLt]
      change BatchScoreCap G v (canonicalArrival (canonicalHistory G T (pathReadAt K [] tr i).1))
      rw [←hU]
      have hPop : H≤(U.state.unseen.card:ℝ) := by
        have hh := C.true_exposed_card_bound hSub i.val i.isLt.le Δ (fun x _=>hDeg x)
        unfold trueExposed at hh
        rw [card_univ,hState _ i.isLt.le] at hh
        dsimp only [H,N,F]
        apply sub_le_iff_le_add.mpr
        have hNat : Fintype.card V ≤ U.state.unseen.card+K*(Δ+1) := by
          have hK' := Nat.mul_le_mul_right (Δ+1) i.isLt.le
          have hNor : (Fintype.card V - U.state.unseen.card) ≤ (i : ℕ)*(Δ+1) := hh
          omega
        exact_mod_cast hNat
      have hQuota : U.quota≤r := by
        rw [show U.quota=(S∩U.state.unseen).card from hQuan i,←hSr]
        exact card_le_card inter_subset_left
      have hh := canonical_batchscore_from_population G U Δ r H hH hPop hQuota hDeg
      cases hact : canonicalArrival U <;> simp only [hact,BatchScoreCap] at hh ⊢
      exact ⟨hh.1,hh.2.trans hV⟩
    have hsamp : ∀ x,((hostHits G x S).card:ℝ)≤M := by
      intro x
      have hh := hMax x (mem_univ _)
      rw [sampled_neighbor_recount G P0 S hSub] at hh
      exact Nat.cast_le.mpr hh.le
    have hNoise' (n : ℕ) (hn : n≤K) : |∑ i∈range n,(C.netOffspring i-
      (if i∈C.popIndices then actualCursorOffspringMean G (truePathCursor G T K tr i)-1 else 0))|≤E := by
      have he := hNoise n hn
      unfold intervalScalar at he
      simp only [Nat.zero_add] at he
      have hE : (∑ i∈range n,(C.netOffspring i-
        (if i∈C.popIndices then actualCursorOffspringMean G (truePathCursor G T K tr i)-1 else 0)))=
          ∑ i∈range n,innovationOnPath (predictableScore G (fun _=>1) (canonicalSchedule G T) good)
            K [] tr i := by
        apply sum_congr rfl
        intro i hi
        let j : Fin K := ⟨i,(mem_range.mp hi).trans_le hn⟩
        exact canonical_actual_offspring_innovation G C T tr j (hState i j.isLt.le) (hSame j).2.2 good (hG j)
      rwa [hE]
    have hh := actual_canonical_width_from_raw_drift G S C T tr hSr x0 Δ D B M (√((K:ℝ)*A)) E
      hGap' hD hB (Nat.cast_nonneg _) (Real.sqrt_nonneg _) hDeg hCode hsamp
      (fun i=>⟨hState _ i.isLt.le,hQuan i⟩) (actual_degree_abs_from_sample_energy G S C D A hEnergy) hNoise' hCoef
    obtain ⟨i,hi,hu|hu⟩ := htr
    · have hx := le_sup (f:=fun j=>(active (C.state j).queue).length)
        (mem_range.mpr (Nat.lt_succ_of_le hi))
      have hl := (Nat.cast_le (α:=ℝ)).mpr hx
      rw [hState _ hi] at hl
      exact ((not_le_of_gt hu) (hl.trans hh.1)).elim
    · have hl := hh.2 i hi
      unfold rootCount at hl
      rw [hState _ hi] at hl
      exact ((not_le_of_gt hu) hl).elim
  have hUnion := (probability_mono P _ _ hIn).trans
    (probability_union_le P (fun tr=>¬noiseOK tr) (fun tr=>¬sampleOK tr))
  exact hUnion.trans ((add_le_add hNoiseBound hSampleBound).trans_eq (by ring))

#print axioms actual_width_tail_from_host_second_moment
end
end JSP960.CriticalQuery.FixedSample
