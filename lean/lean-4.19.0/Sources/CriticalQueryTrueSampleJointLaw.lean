module

public import CriticalQueryTruePoissonTrace
public import CriticalQuerySampleDegreeTail
@[expose] public section

/-! A single actual retained sample together with the chronological
canonical answers. This is a probability coupling, not just existence
of some sample for each supported path. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def sampleCursorKernel (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : CanonicalCursor V) : FiniteLaw (Arrival (V:=V)) :=
  match T.state.queue.current with
  | [] =>
    if h : (S∩T.state.unseen).Nonempty then
      mapLaw (uniformRootLaw (S∩T.state.unseen) h) (fun x=>some (.inr x))
    else mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
  | x::_ => mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>some (.inl (S∩hostHits G x T.state.unseen)))

def conditionalSampleObsWeight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    CanonicalCursor V→List (Observation V)→ℝ
  | _,[] => 1
  | T,z::zs => (sampleCursorKernel G S T).mass (fifoArrival z)*
      conditionalSampleObsWeight G S (canonicalAdvance G T (fifoArrival z)) zs

theorem conditional_obs_weight_is_eager (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : CanonicalCursor V) (ys : List (Observation V))
    (hTrace : canonicalTrace G T ys) (hF : feasible T.state.unseen T.quota ys) :
    conditionalSampleObsWeight G S T ys=eagerWeight (fun _=>1) ys (S∩T.state.unseen) := by
  induction ys generalizing T with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | batch B H =>
      obtain ⟨x,old,hX,rfl⟩ := hTrace.1
      let B := hostHits G x T.state.unseen
      let T' := canonicalAdvance G T (some (.inl H))
      simp only [feasible] at hF
      obtain ⟨hB,hHB,hHK,_,hR,hF'⟩ := hF
      have hCap : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card :=
        ⟨hHB,hHK,hR⟩
      have hAdv : T' = ⟨actualPop G T.state x H.toList,T.quota-H.card,hR⟩ := by
        have hc : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
            T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := hCap
        simp only [T',canonicalAdvance,hX,dite_eq_left hc]
      have hU : T'.state.unseen=T.state.unseen\B := by rw [hAdv]; rfl
      have hK : T'.quota=T.quota-H.card := by rw [hAdv]
      have hTail := ih T' hTrace.2 (by rw [hU,hK]; exact hF')
      have hEq : (S∩T.state.unseen)∩B=S∩B := by
        ext z
        simp only [mem_inter]
        exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hB h.2⟩,h.2⟩⟩
      have hD : S∩(T.state.unseen\B)=(S∩T.state.unseen)\B := by
        ext z
        simp only [mem_inter,mem_sdiff]
        tauto
      change (sampleCursorKernel G S T).mass (some (.inl H))*
        conditionalSampleObsWeight G S T' ys=_
      rw [hTail,hU,hD]
      simp only [sampleCursorKernel,hX,mapLaw,pushMass,Fintype.sum_unique,nilLaw,Option.some.injEq,Sum.inl.injEq,
        eagerWeight]
      change (if S∩B=H then (1:ℝ) else 0)*_=(if (S∩T.state.unseen)∩B=H then _ else 0)
      rw [hEq]
      split <;> simp [B]
    | restart x =>
      have hX : T.state.queue.current=[] := hTrace.1
      cases hQ : T.quota with
      | zero => simp [feasible,hQ] at hF
      | succ k =>
        have hF' := hF
        rw [hQ] at hF'
        obtain ⟨hx,hK,hRest⟩ := hF'
        let U := S∩T.state.unseen
        let T' := canonicalAdvance G T (some (.inr x))
        have hA : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card := by
          rw [hQ,Nat.succ_sub_one]
          exact ⟨hx,Nat.succ_pos _,hK⟩
        have hU : T'.state.unseen=T.state.unseen.erase x := by
          simp only [T',canonicalAdvance,hX,dite_eq_left hA,actualRestart]
        have hK' : T'.quota=k := by
          simp only [T',canonicalAdvance,hX,dite_eq_left hA]
          omega
        have hTail := ih T' hTrace.2 (by rw [hU,hK']; exact hRest)
        have hD : S∩T.state.unseen.erase x=U.erase x := by ext z; simp [U,and_left_comm]
        change (sampleCursorKernel G S T).mass (some (.inr x))*
          conditionalSampleObsWeight G S T' ys=_
        rw [hTail,hU,hD]
        change (sampleCursorKernel G S T).mass (some (.inr x))*_ =
          if x∈U then 1/(U.card:ℝ)*eagerWeight (fun _=>1) ys (U.erase x) else 0
        by_cases hxS : x∈U
        · have hN : U.Nonempty := ⟨x,hxS⟩
          have hh : (sampleCursorKernel G S T).mass (some (.inr x))=1/(U.card:ℝ) := by
            unfold sampleCursorKernel
            simpa only [hX,dite_eq_left (show (S∩T.state.unseen).Nonempty from hN),arrivalLaw] using
              canonical_root_mass G x U hN hxS
          rw [hh,ite_eq_left hxS]
        · rw [ite_eq_right hxS]
          have hh : (sampleCursorKernel G S T).mass (some (.inr x))=0 := by
            cases U.eq_empty_or_nonempty with
            | inl hE =>
              have hn : ¬U.Nonempty := by simp [hE]
              simp [sampleCursorKernel,hX,show S∩T.state.unseen=U from rfl,hn,mapLaw,pushMass]
            | inr hN =>
              unfold sampleCursorKernel
              simp only [hX,show S∩T.state.unseen=U from rfl,dite_eq_left hN,mapLaw,pushMass,
                Option.some.injEq,Sum.inr.injEq]
              exact sum_eq_zero (fun y _=>by
                by_cases h : y=x
                · subst y; simp [uniformRootLaw,hxS]
                · simp [h])
          rw [hh,zero_mul]

def conditionalSamplePathLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (n : ℕ) (hs : List (Arrival (V:=V))) :
      FiniteLaw (Path (Arrival (V:=V)) n) :=
  pathLaw (fun h=>sampleCursorKernel G S (canonicalHistory G T h)) hs n

theorem conditional_sample_path_mass (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (T : CanonicalCursor V) (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n)
    (obs : List (Observation V)) (hSame : obs.map fifoArrival=pathPayloads n tr) :
    (conditionalSamplePathLaw G T S n hs).mass tr=
      conditionalSampleObsWeight G S (canonicalHistory G T hs) obs := by
  induction n generalizing hs obs with
  | zero =>
    cases obs with
    | nil => rfl
    | cons o ys => simp [pathPayloads] at hSame
  | succ n ih =>
    cases obs with
    | nil => simp [pathPayloads] at hSame
    | cons o ys =>
      obtain ⟨hO,hR⟩ := List.cons.inj hSame
      change (sampleCursorKernel G S (canonicalHistory G T hs)).mass tr.1 *
        (conditionalSamplePathLaw G T S n (tr.1::hs)).mass tr.2 = _
      rw [ih _ _ _ hR]
      simp only [conditionalSampleObsWeight,hO,canonicalHistory]

#print axioms conditional_obs_weight_is_eager
#print axioms conditional_sample_path_mass

def jointSampleCanonical (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) :
      FiniteLaw (Finset V × Path (Arrival (V:=V)) n) :=
  join (retainedSliceLaw P r hr) (fun S => conditionalSamplePathLaw G (initCanonical P r hr) S n [])

private theorem joint_snd_path_atom {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq Z]
    (p : FiniteLaw A) (K : A→FiniteLaw Z) (z : Z) :
    (mapLaw (join p K) Prod.snd).mass z = pathMean p (fun a=>(K a).mass z) := by
  change (∑ q : A×Z,if q.2=z then (join p K).mass q else 0)=_
  rw [Fintype.sum_prod_type]
  unfold pathMean
  apply sum_congr rfl
  intro a _
  simp only [join]
  rw [sum_eq_single z]
  · simp only [ite_true]
  · intro z' _ h
    exact ite_eq_right h
  · simp

private theorem finite_law_eq_from_positive_atoms {X : Type*} [Fintype X] (p q : FiniteLaw X)
    (h : ∀ x,0<p.mass x→q.mass x=p.mass x) : p=q := by
  classical
  let S := (univ : Finset X).filter (fun x=>0<p.mass x)
  have hS : (∑ x∈S,p.mass x)=1 := by
    rw [←p.total]
    apply sum_subset (filter_subset _ _)
    intro x _ hx
    exact le_antisymm (le_of_not_gt (fun h=>hx (mem_filter.mpr ⟨mem_univ _,h⟩))) (p.nonneg x)
  have hSq : (∑ x∈S,q.mass x)=1 := by
    rw [←hS]
    exact sum_congr rfl (fun x hx=>h x (mem_filter.mp hx).2)
  have hQ0 : (∑ x∈univ\S,q.mass x)=0 := by
    have hh : (∑ x∈univ\S,q.mass x)+(∑ x∈S,q.mass x)=(∑ x,q.mass x) :=
      sum_sdiff (subset_univ S)
    linarith [q.total]
  apply eqLaw_of_mass
  funext x
  by_cases hx : 0<p.mass x
  · exact (h x hx).symm
  · have hz : p.mass x=0 := le_antisymm (le_of_not_gt hx) (p.nonneg x)
    have hm : x∈univ\S := by simp [S,hx]
    have hq := (single_le_sum (fun y _=>q.nonneg y) hm).trans_eq hQ0
    exact hz.trans (le_antisymm hq (q.nonneg x)).symm

theorem true_sample_canonical_path_marginal (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r) :
    canonicalPathLaw G (initCanonical P r hr) n [] =
      mapLaw (jointSampleCanonical G P r hr n) Prod.snd := by
  apply finite_law_eq_from_positive_atoms
  intro tr hp
  let T := initCanonical P r hr
  obtain ⟨obs,hAlign,hTrace,hFeas,hMass⟩ := early_canonical_unconditional_initial_path_atom G P r hr n hn tr hp
  rw [hMass,jointSampleCanonical,joint_snd_path_atom,pathMean_sliceLaw]
  unfold sliceMean
  apply congrArg (fun x : ℝ=>x/((P.powersetCard r).card:ℝ))
  apply sum_congr rfl
  intro S hS
  change (conditionalSamplePathLaw G T S n []).mass tr=eagerWeight (fun _=>1) obs S
  rw [conditional_sample_path_mass G S T n [] tr obs hAlign]
  change conditionalSampleObsWeight G S T obs=eagerWeight (fun _=>1) obs S
  rw [conditional_obs_weight_is_eager G S T obs hTrace hFeas]
  change eagerWeight (fun _=>1) obs (S∩P)=eagerWeight (fun _=>1) obs S
  rw [inter_eq_left.mpr (mem_powersetCard.mp hS).1]

/-- Genuine one-sample transfer: any supported joint trajectory
has each raw atom and the exact original retained size. -/
theorem joint_sample_positive_is_eager (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (S : Finset V) (tr : Path (Arrival (V:=V)) n)
    (hJ : 0<(jointSampleCanonical G P r hr n).mass (S,tr)) :
    S∈P.powersetCard r ∧
    ∃ obs, obs.map fifoArrival=pathPayloads n tr ∧
      canonicalTrace G (initCanonical P r hr) obs ∧ feasible P r obs ∧
      0<eagerWeight (fun _=>1) obs S := by
  classical
  let T := initCanonical P r hr
  let p := retainedSliceLaw P r hr
  let K := fun S=>conditionalSamplePathLaw G T S n []
  change 0<p.mass S*(K S).mass tr at hJ
  have hK := pos_of_mul_pos_right hJ (p.nonneg S)
  have hP := pos_of_mul_pos_left hJ ((K S).nonneg tr)
  have hS : S∈P.powersetCard r := by
    by_contra hn
    change 0<(if S∈P.powersetCard r then 1/((P.powersetCard r).card:ℝ) else 0) at hP
    rw [ite_eq_right hn] at hP
    linarith
  have hRaw : 0<(canonicalPathLaw G T n []).mass tr := by
    rw [true_sample_canonical_path_marginal G P r hr n hn]
    change 0 < ∑ z, if z.2=tr then (jointSampleCanonical G P r hr n).mass z else 0
    let f (z : Finset V × Path (Arrival (V:=V)) n) :=
      if z.2=tr then (jointSampleCanonical G P r hr n).mass z else 0
    have hf : ∀ z,0≤f z := by
      intro z; dsimp [f]; split
      · exact (jointSampleCanonical G P r hr n).nonneg z
      · exact le_rfl
    have h := single_le_sum (f:=f) (fun z _=>hf z) (mem_univ (S,tr))
    change (if tr=tr then (jointSampleCanonical G P r hr n).mass (S,tr) else 0)≤_ at h
    rw [ite_eq_left rfl] at h
    exact hJ.trans_le h
  obtain ⟨obs,hAlign,hTrace,hFeas,_⟩ := early_canonical_unconditional_initial_path_atom G P r hr n hn tr hRaw
  refine ⟨hS,obs,hAlign,hTrace,hFeas,?_⟩
  have hm := conditional_sample_path_mass G S T n [] tr obs hAlign
  have hs := conditional_obs_weight_is_eager G S T obs hTrace hFeas
  change (K S).mass tr=conditionalSampleObsWeight G S T obs at hm
  change conditionalSampleObsWeight G S T obs=eagerWeight (fun _=>1) obs (S∩P) at hs
  rwa [hm,hs,inter_eq_left.mpr (mem_powersetCard.mp hS).1] at hK

#print axioms true_sample_canonical_path_marginal
#print axioms joint_sample_positive_is_eager


local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

theorem sample_gate_transfers_to_canonical_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r)
    (good : Finset V→Prop) :
    probability (canonicalPathLaw G (initCanonical P r hr) n []) (fun tr=>
       ¬∃ S,0<(jointSampleCanonical G P r hr n).mass (S,tr) ∧ good S)≤
      sliceMean P r (fun S=>if ¬good S then 1 else 0) := by
  classical
  let Q := jointSampleCanonical G P r hr n
  let R := fun S=>conditionalSamplePathLaw G (initCanonical P r hr) S n []
  let bad (tr : Path (Arrival (V:=V)) n) := ¬∃ S,0<Q.mass (S,tr) ∧ good S
  have hE : probability (mapLaw Q Prod.snd) bad=probability Q (fun z=>bad z.2) := by
    rw [show probability (mapLaw Q Prod.snd) bad=pathMean (mapLaw Q Prod.snd)
      (fun tr=>if bad tr then (1:ℝ) else 0) by
        unfold probability pathMean
        exact sum_congr rfl fun x _=>by by_cases h : bad x <;> simp [h],
      pathMean_mapLaw]
    unfold probability pathMean
    exact sum_congr rfl fun x _=>by by_cases h : bad x.2 <;> simp [h]
  rw [true_sample_canonical_path_marginal G P r hr n hn]
  change probability (mapLaw Q Prod.snd) bad≤_
  rw [hE]
  calc
    _ ≤ probability Q (fun z=>¬good z.1) := by
      unfold probability
      apply sum_le_sum
      intro z _
      by_cases hp : 0<Q.mass z
      · by_cases hz : bad z.2
        · have hng : ¬good z.1 := fun hg=>hz ⟨z.1,hp,hg⟩
          simp [hz,hng]
        · by_cases hg : good z.1 <;> simp [hz,hg,Q.nonneg z]
      · have hh : Q.mass z=0 := le_antisymm (le_of_not_gt hp) (Q.nonneg z)
        simp [hh]
    _ = _ := by
      change probability (join (retainedSliceLaw P r hr) R) (fun z=>¬good z.1)=_
      rw [probability_join,←pathMean_sliceLaw P r hr]
      unfold pathMean
      apply sum_congr rfl
      intro S _
      change _*probability (R S) (fun _=>¬good S)=_
      rw [probability_const]

theorem true_sample_degree_guard_transfers (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (n : ℕ) (hn : n≤r) (M : ℕ) (a : ℝ)
    (hD : ∀ w∈P, (((hostHits G w P).card):ℝ)*((r:ℝ)/P.card)≤a) :
    probability (canonicalPathLaw G (initCanonical P r hr) n []) (fun tr=>
       ¬∃ S,0<(jointSampleCanonical G P r hr n).mass (S,tr) ∧
         ∀ w∈P,(S∩hostHits G w P).card<M)≤(P.card:ℝ)*expCoeff a M := by
  classical
  apply (sample_gate_transfers_to_canonical_tape G P r hr n hn
    (fun S=>∀ w∈P,(S∩hostHits G w P).card<M)).trans
  apply le_trans _ (sample_degree_union_tail G P r M hr a hD)
  apply sliceMean_mono
  intro S
  have hh : (¬∀ w∈P,(S∩hostHits G w P).card<M) ↔ ∃ w∈P,M≤(S∩hostHits G w P).card := by
    simp only [not_forall,not_lt,exists_prop]
  split
  · rename_i hp
    simp [hh.mp hp]
  · split <;> norm_num

#print axioms true_sample_degree_guard_transfers

end
end JSP960.CriticalQuery.FixedSample
