module

public import CriticalQueryActualLateNativeCyclicPGWChartProfile
public import CriticalQueryActualLateNativeCyclicPGWRootOrder
public import CriticalQueryActualLateNativeCyclicPGWChartChildren
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 13000000 in
theorem native_pgw_chart_root_code {r L : ℕ} {G : SimpleGraph (Fin r)}
    (j : Fin L→Fin r) (d : Fin r)
    (X : Type*) (A : X→NativePgwGraphChart G) (base : X)
    (hL : ∀ x,(A x).ls=nativeCyclicCanonicalSeedList (fun l=>some (j l))) :
    ∃ code : X→nativePgwSeedOrderCode (fun l=>(j l).val),
      ∀ x y,code x=code y→
      (List.range' 0 (A x).ls.sum).map ((A x).labelNat d)=
      (List.range' 0 (A y).ls.sum).map ((A y).labelNat d) := by
  let u := fun l : Fin L=>some (j l)
  let ls := nativeCyclicCanonicalSeedList u
  let K := nativePGWCatalog L
  let S := nativePGWSeedSupports r 0 ls
  let N (l : Fin L) := S.filter (fun B=>B.card=l.val+4)
  have hFit : 0+ls.sum≤r := by
    have he : (A base).ls=ls := hL base
    rw [Nat.zero_add,←he]
    exact (A base).hD.1.trans (A base).hR
  have hLens (l : ℕ) (h : l∈ls) : 4≤l∧l∈K := native_pgw_seed_lengths_exact u l h
  have hN (l : Fin L) : (N l).card=(j l).val := by
    unfold N S
    rw [native_pgw_seed_support_histogram r 0 ls hFit (fun l h=>by have hh := (hLens l h).1;omega)]
    exact native_pgw_seed_list_exact_count u l
  let idx (l : Fin L) : Fin (j l).val≃↥(N l) :=
    ((Fintype.equivFin ↥(N l)).trans (finCongr ((Fintype.card_coe (N l)).trans (hN l)))).symm
  have hh (x : X) (l : Fin L) (a : Fin (j l).val) :
      ∃ v : Fin (l.val+4)↪Fin r,
      univ.image v=(idx l a).val.map (A x).σ.toEmbedding ∧
      (∀ i, G.Adj (v i) (v (i+1))) ∧
      (∀ i k,G.Adj (v i) (v k)→k=i+1∨k=i-1)∧
      ∃ o,(idx l a).val=nativePGWInterval r o (l.val+4)∧
        ∀ i,((A x).σ.symm (v i)).val=o+i.val := by
    have hM := mem_filter.mp (idx l a).property
    have hS : (idx l a).val∈nativePGWSeedSupports r 0 (A x).ls := by
      rw [hL x]
      exact hM.1
    exact native_pgw_chart_ordered_seed_word (A x) _ hS _ hM.2 (by omega)
  let v (x : X) (l : Fin L) (a : Fin (j l).val) := (hh x l a).choose
  have hSpec (x : X) (l : Fin L) (a : Fin (j l).val) := (hh x l a).choose_spec
  have hAdj (x : X) (l : Fin L) (a : Fin (j l).val) (i : Fin (l.val+4)) :
      G.Adj (v x l a i) (v x l a (i+1)) := (hSpec x l a).2.1 i
  have hI (x : X) (l : Fin L) : Function.Injective (fun a=>univ.image (v x l a)) := by
    intro a b he
    change univ.image (v x l a)=univ.image (v x l b) at he
    rw [(hSpec x l a).1,(hSpec x l b).1] at he
    have he' := Finset.map_injective (A x).σ.toEmbedding he
    exact (idx l).injective (Subtype.ext he')
  have hMatch (x : X) (l : Fin L) (a : Fin (j l).val) : ∃ b,univ.image (v x l a)=univ.image (v base l b) := by
    let B := (idx l a).val
    let H := B.map (A x).σ.toEmbedding
    have hCat (z : X) : forestCoreCatalogLengths G K=
        S.image (fun B=>B.map (A z).σ.toEmbedding) := by
      have hs := native_pgw_chart_catalogue_images (A z) K (fun len h=>(hLens len
        ((congrArg (fun L : List ℕ=>len∈L) (hL z)).mp h)).2)
      rw [hL z] at hs
      exact hs
    have hG : H∈forestCoreCatalogLengths G K := by
      rw [hCat x]
      exact mem_image.mpr ⟨B,(mem_filter.mp (idx l a).property).1,rfl⟩
    rw [hCat base] at hG
    obtain ⟨B',hS',hEq⟩ := mem_image.mp hG
    have hB' : B'.card=l.val+4 := by
      have h := congrArg Finset.card hEq
      rw [card_map,show H.card=B.card by unfold H;rw [card_map]] at h
      exact h.trans (mem_filter.mp (idx l a).property).2
    let b := (idx l).symm ⟨B',mem_filter.mpr ⟨hS',hB'⟩⟩
    refine ⟨b,?_⟩
    rw [(hSpec base l b).1,(hSpec x l a).1]
    have hB : (idx l b).val=B' := congrArg Subtype.val ((idx l).apply_symm_apply ⟨B',mem_filter.mpr ⟨hS',hB'⟩⟩)
    rw [hB]
    exact hEq.symm
  obtain ⟨enc⟩ := native_pgw_ring_profile_order_encoding G (fun l=>(j l).val)
    (v base) (hAdj base) (fun l a=>(hSpec base l a).2.2.1)
  let c (x : X) := enc ⟨v x,hAdj x,hI x,hMatch x⟩
  refine ⟨c,?_⟩
  intro x y he
  have hp : v x=v y := congrArg Subtype.val (enc.injective he)
  rw [hL x,hL y]
  apply List.map_congr_left
  intro rank hRank
  have hr : rank<ls.sum := by have hh := (List.mem_range'_1.mp hRank).2; simpa using hh
  have hX : rank<r := hr.trans_le (by simpa using hFit)
  let z : Fin r := ⟨rank,hX⟩
  have hz : z.val<(A x).ls.sum := by rw [hL x]; exact hr
  obtain ⟨B,hB,hR⟩ := native_pgw_chart_seed_support_covers (A x) z hz
  have hBS : B∈S := by
    change B∈nativePGWSeedSupports r 0 ls
    have he : (A x).ls=ls := hL x
    rw [←he]
    exact hB
  obtain ⟨pre,l,post,hLu,hA⟩ := (native_pgw_seed_support_mem r 0 ls B).1 hBS
  have hm : l∈ls := by rw [hLu]; simp
  have hℓ := hLens l hm
  obtain ⟨a,ha,hLl⟩ := mem_image.mp hℓ.2
  let ℓ : Fin L := ⟨a,mem_range.mp ha⟩
  have hℓ' : ℓ.val+4=l := hLl
  have hFit' : (0+pre.sum)+l≤r := by
    have hS := hFit
    rw [hLu,List.sum_append,List.sum_cons] at hS
    omega
  have hBcard : B.card=ℓ.val+4 := by rw [hA,hℓ']; exact native_pgw_interval_card r _ _ hFit'
  let b := (idx ℓ).symm ⟨B,mem_filter.mpr ⟨hBS,hBcard⟩⟩
  have hBval : (idx ℓ b).val=B := congrArg Subtype.val ((idx ℓ).apply_symm_apply ⟨B,mem_filter.mpr ⟨hBS,hBcard⟩⟩)
  obtain ⟨ox,hox,hx⟩ := (hSpec x ℓ b).2.2.2
  obtain ⟨oy,hoy,hy⟩ := (hSpec y ℓ b).2.2.2
  have hBE := mem_filter.mp (idx ℓ b).property
  have hBx : (idx ℓ b).val∈nativePGWSeedSupports r 0 (A x).ls := by rw [hL x]; exact hBE.1
  have hBy : (idx ℓ b).val∈nativePGWSeedSupports r 0 (A y).ls := by rw [hL y]; exact hBE.1
  have hOx := native_pgw_interval_fits_of_entered (A x) _ hBx _ hBE.2 _ hox
  have hOy := native_pgw_interval_fits_of_entered (A y) _ hBy _ hBE.2 _ hoy
  have hOff : ox=oy := native_pgw_interval_start_unique r ox oy _ (by omega) hOx hOy (hox.symm.trans hoy)
  have hZ : z∈nativePGWInterval r ox (ℓ.val+4) := by rw [←hox,hBval]; exact hR
  obtain ⟨h1,h2⟩ := (mem_filter.mp hZ).2
  let p : Fin (ℓ.val+4) := ⟨rank-ox,by change rank<ox+_ at h2; omega⟩
  have hxy := congrFun (congrFun hp ℓ) b
  have hpEq : v x ℓ b p=v y ℓ b p := congrArg (fun f : Fin (ℓ.val+4)↪Fin r=>f p) hxy
  have hRankₓ : ((A x).σ.symm (v x ℓ b p)).val=rank := by
    rw [hx]
    change ox+(rank-ox)=rank
    change ox≤rank at h1
    omega
  have hRankᵧ : ((A y).σ.symm (v y ℓ b p)).val=rank := by
    rw [hy,←hOff]
    change ox+(rank-ox)=rank
    change ox≤rank at h1
    omega
  have h1 : (A x).labelNat d rank=v x ℓ b p := by
    rw [←hRankₓ]
    exact (A x).labelNat_rank d _
  have h2 : (A y).labelNat d rank=v y ℓ b p := by
    rw [←hRankᵧ]
    exact (A y).labelNat_rank d _
  exact h1.trans (hpEq.trans h2.symm)

#print axioms native_pgw_chart_root_code
end
end JSP960.CriticalQuery.FixedSample

