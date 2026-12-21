module

public import CriticalQueryPhysicalRawRateVector
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def OrdinalDepthCorrect (F : AbstractOrdinalFIFO) (level : ℕ→ℕ) : Prop :=
  ∀ x<F.known,match F.parent x with
    | none => level x=0
    | some y => y<x ∧ level x=level y+1

theorem ordinal_ancestral_chain_at_depth
    (F : AbstractOrdinalFIFO) (level : ℕ→ℕ) (hl : OrdinalDepthCorrect F level)
    (m x : ℕ) (hx : x<F.known) (hm : m≤level x) :
    ∃ A : OrdinalAncestryChain F m,A.vertex (Fin.last m)=x ∧
      ∀ i : Fin (m+1), A.vertex i<F.known ∧ level (A.vertex i)=level x-m+i.val := by
  induction m generalizing x with
  | zero =>
    refine ⟨⟨fun _=>x,?_,fun i=>i.elim0⟩,rfl,?_⟩
    · intro i j hij
      have hh : i.val<j.val := hij
      omega
    · intro i
      have h0 : i.val=0 := by omega
      simp [hx,h0]
  | succ m ih =>
    have hu := hl x hx
    cases hParent : F.parent x with
    | none =>
      rw [hParent] at hu
      dsimp only at hu
      omega
    | some y =>
      rw [hParent] at hu
      obtain ⟨A,hEnd,hDepth⟩:=ih y (hu.1.trans hx) (by omega)
      let v : Fin (m+2)→ℕ := Fin.lastCases x A.vertex
      have hlast : v (Fin.last (m+1))=x := by simp [v]
      have hcast (i : Fin (m+1)) : v i.castSucc=A.vertex i := by simp [v]
      have hcastCast (i : Fin m) : (i.castSucc.castSucc : Fin (m+2))=i.castSucc.castSucc := rfl
      have hcastSucc (i : Fin m) : (i.castSucc.succ : Fin (m+2))=i.succ.castSucc := by
        apply Fin.ext
        rfl
      have hlastCast : (Fin.last m).succ=Fin.last (m+1) := by apply Fin.ext; rfl
      have hs : StrictMono v := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        refine Fin.lastCases ?_ (fun j=>?_) i
        · rw [hcast,hlastCast,hlast,hEnd]
          exact hu.1
        · rw [hcastSucc,hcast,hcast]
          exact A.strictly (Nat.lt_succ_self _)
      have hp : ∀ i : Fin (m+1), F.parent (v i.succ)=some (v i.castSucc) := by
        intro i
        refine Fin.lastCases ?_ (fun j=>?_) i
        · rw [hlastCast,hlast,hcast,hEnd,hParent]
        · rw [hcastSucc,hcast,hcast]
          exact A.parent j
      refine ⟨⟨v,hs,hp⟩,hlast,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · change v (Fin.last (m+1))<F.known ∧
          level (v (Fin.last (m+1)))=level x-(m+1)+(m+1)
        rw [hlast]
        exact ⟨hx,by omega⟩
      · change v j.castSucc<F.known ∧ level (v j.castSucc)=level x-(m+1)+j.val
        rw [hcast]
        exact ⟨(hDepth j).1,by have H := (hDepth j).2; omega⟩

theorem ordinal_two_chains_disjoint_from_distinct_equal_layer_starts
    (F : AbstractOrdinalFIFO) (level : ℕ→ℕ) (base l r : ℕ)
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hL : ∀ i : Fin (l+1),level (L.vertex i)=base+i.val)
    (hR : ∀ i : Fin (r+1),level (R.vertex i)=base+i.val)
    (hSep : L.vertex 0≠R.vertex 0) : ∀ i j,L.vertex i≠R.vertex j := by
  have hAux : ∀ (k : ℕ) (h1 : k<l+1) (h2 : k<r+1),
      L.vertex ⟨k,h1⟩=R.vertex ⟨k,h2⟩→L.vertex 0=R.vertex 0 := by
    intro k
    induction k with
    | zero => exact fun _ _ he=>he
    | succ k ih =>
      intro h1 h2 he
      have hl : k<l := by omega
      have hr : k<r := by omega
      let il : Fin l := ⟨k,hl⟩
      let ir : Fin r := ⟨k,hr⟩
      have he' : L.vertex il.succ=R.vertex ir.succ := he
      have hp := congrArg F.parent he'
      rw [L.parent,R.parent] at hp
      exact ih (by omega) (by omega) (Option.some.inj hp)
  intro i j he
  have hD := congrArg level he
  rw [hL,hR] at hD
  have he' : i.val=j.val := by omega
  have hJ : i.val<r+1 := he'.symm ▸ j.isLt
  have he'' : L.vertex ⟨i.val,i.isLt⟩=R.vertex ⟨i.val,hJ⟩ := by
    have heq : (⟨i.val,hJ⟩ : Fin (r+1))=j := Fin.ext he'
    simpa only [heq] using he
  exact hSep (hAux i.val i.isLt hJ he'')

theorem raw_endpoint_plan_from_disjoint_layer_chains
    (F : AbstractOrdinalFIFO) (level : ℕ→ℕ) (base l r known S : ℕ) (ω ε N : ℝ)
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hL : ∀ i : Fin (l+1),level (L.vertex i)=base+i.val)
    (hR : ∀ i : Fin (r+1),level (R.vertex i)=base+i.val)
    (hSep : L.vertex 0≠R.vertex 0)
    (hl : L.vertex 0<known) (hr : R.vertex 0<known)
    (hlf : L.vertex (Fin.last l)<F.known) (hrf : R.vertex (Fin.last r)<F.known)
    (hlNew : ∀ i : Fin l, known≤L.vertex i.succ) (hrNew : ∀ i : Fin r, known≤R.vertex i.succ)
    (hSum : l+r≤S) (hMix : ω^l*(2*N)≤ε ∧ ω^r*(2*N)≤ε) :
    Nonempty (RawEndpointPlan F known S ω ε N) := by
  have hl0 : ordinalChainProgress L known=0 := card_eq_zero.mpr (by
    ext i
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    exact not_lt_of_ge (hlNew i))
  have hr0 : ordinalChainProgress R known=0 := card_eq_zero.mpr (by
    ext i
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    exact not_lt_of_ge (hrNew i))
  exact ⟨⟨l,r,L,R,ordinal_two_chains_disjoint_from_distinct_equal_layer_starts F level base l r
    L R hL hR hSep,hl,hr,hlf,hrf,by simpa only [hl0,hr0,Nat.sub_zero] using hSum,
      by simpa only [hl0,hr0,Nat.sub_zero] using hMix⟩⟩

#print axioms ordinal_ancestral_chain_at_depth
#print axioms raw_endpoint_plan_from_disjoint_layer_chains
end
end JSP960.CriticalQuery.FixedSample
