module

public import CriticalQueryActualLateNativeCyclicPGWChartParent
public import CriticalQueryActualLateNativeReferenceForestAtomPGWSupportProfile
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 7700000 in
theorem native_pgw_chart_ordered_seed_word {r : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (B : Finset (Fin r))
    (hB : B∈nativePGWSeedSupports r 0 F.ls) (j : ℕ) (hJ : B.card=j) (hj : 4≤j) :
    ∃ e : Fin j↪Fin r, univ.image e=B.map F.σ.toEmbedding ∧
      (∀ i : Fin j, letI : NeZero j := ⟨by omega⟩; G.Adj (e i) (e (i+1))) ∧
      (∀ i k : Fin j, letI : NeZero j := ⟨by omega⟩;
          G.Adj (e i) (e k)→k=i+1∨k=i-1) ∧
      ∃ o,B=nativePGWInterval r o j ∧ ∀ i : Fin j,(F.σ.symm (e i)).val=o+i.val := by
  obtain ⟨pre,l,post,hl,hI⟩ := (native_pgw_seed_support_mem r 0 F.ls B).1 hB
  have hI' : B=nativePGWInterval r pre.sum l := by simpa only [Nat.zero_add] using hI
  have hFit : pre.sum+l≤F.ls.sum := by rw [hl,List.sum_append,List.sum_cons]; omega
  have hFitR : pre.sum+l≤r := hFit.trans (F.hD.1.trans F.hR)
  have h' : B.card=l := by rw [hI']; exact native_pgw_interval_card r pre.sum l hFitR
  have he : l=j := h'.symm.trans hJ
  rw [he] at hI' hl hFit hFitR
  letI : NeZero j := ⟨by omega⟩
  let e₀ : Fin j↪Fin r :=
    ⟨fun i=>⟨pre.sum+i.val,by have := i.isLt; omega⟩,
      fun i k h=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let e := e₀.trans F.σ.toEmbedding
  have hi₀ : univ.image e₀=B := by
    rw [hI']
    ext x
    simp only [nativePGWInterval,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨i,rfl⟩
      change pre.sum≤pre.sum+i.val ∧ pre.sum+i.val<pre.sum+j
      have := i.isLt
      omega
    · rintro ⟨h₁,h₂⟩
      refine ⟨⟨x.val-pre.sum,by omega⟩,Fin.ext ?_⟩
      change pre.sum+(x.val-pre.sum)=x.val
      omega
  have hBlock (i k : Fin j) : G.Adj (e i) (e k)↔
      (pre.sum+i.val,pre.sum+k.val)∈nativePGWRingBlock pre.sum j := by
    change G.Adj (F.σ (e₀ i)) (F.σ (e₀ k))↔_
    rw [F.hAdj]
    have h₁ := i.isLt
    have h₂ := k.isLt
    exact (native_pgw_decorated_seed_tests F.ls F.D F.hD (pre.sum+i.val)
        (pre.sum+k.val) (by omega) (by omega)).trans
      (native_pgw_seed_ring_inside 0 F.ls pre.sum j post pre hl (by simp)
        (pre.sum+i.val) (pre.sum+k.val) (by omega) (by omega) (by omega) (by omega))
  have hStep (i : Fin j) : (i+1).val=(i.val+1)%j := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<j)]
  refine ⟨e,?_,?_,?_,pre.sum,hI',?_⟩
  · rw [←hi₀,Finset.map_eq_image,image_image]
    rfl
  · intro i
    apply (hBlock i (i+1)).2
    exact (native_pgw_ring_block_mem _ _ _ _).2
      ⟨i.val,i.isLt,Or.inl ⟨rfl,congrArg (pre.sum+·) (hStep i)⟩⟩
  · intro i k h
    obtain ⟨b,hb,ha|ha⟩ := (native_pgw_ring_block_mem _ _ _ _).mp ((hBlock i k).mp h)
    · left
      have hbi : b=i.val := by omega
      rw [hbi] at ha
      apply Fin.ext
      rw [hStep]
      omega
    · right
      have hbk : b=k.val := by omega
      rw [hbk] at ha
      have h' : i=k+1 := by apply Fin.ext; rw [hStep]; omega
      rw [h',add_sub_cancel_right]
  · intro i
    change (F.σ.symm (F.σ (e₀ i))).val=_
    rw [Equiv.symm_apply_apply]
    rfl

theorem native_pgw_chart_seed_support_covers {r : ℕ}
    {G : SimpleGraph (Fin r)} (F : NativePgwGraphChart G) (x : Fin r) (h : x.val<F.ls.sum) :
    ∃ B∈nativePGWSeedSupports r 0 F.ls,x∈B := by
  obtain ⟨pre,l,post,hl,h₁,h₂⟩ := native_pgw_seed_list_block F.ls x.val h
  let B := nativePGWInterval r pre.sum l
  refine ⟨B,(native_pgw_seed_support_mem _ _ _ _).2 ⟨pre,l,post,hl,by simp [B]⟩,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩

#print axioms native_pgw_chart_ordered_seed_word
#print axioms native_pgw_chart_seed_support_covers
end
end JSP960.CriticalQuery.FixedSample

