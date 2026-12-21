module

public import TrueFourCycleMixedLexChamber
public import TrueFourCycleMixedPhysicalMass
@[expose] public section

/-! Fixed physical and raw numbering for a decoded mixed shape. Exactly
one raw clock is keyed per retained physical birth. The metadata is a
job letter per type, not a permutation of all clocks; strict order of
the segments follows from the visible-shape certificate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

structure NumberedMixedShape (G : LabelledPlane PhysicalShapeNode) (M : Finset Edge)
    (os : List Offer) {J W : ℕ} (job : Offer → Fin J)
    (replica : Fin J → Offer → Fin W) where
  nChain : ℕ
  length : Fin nChain → ℕ
  key : (Σ j, Fin (length j)) ↪ OfferType os × Fin W
  valInjective : Function.Injective (fun a => (key a).1.val)
  inBan : ∀ a, (key a).1.val ∈ G.shapeBan
  ontoBan : ∀ T ∈ G.shapeBan, ∃ a, (key a).1.val = T
  tag : ∀ a, (key a).2 = replica (job (key a).1.val) (key a).1.val
  increasing : ∀ x : OfferType os × Fin W → ℝ,
    G.shapeClockOrder M (mixedLexClock (fun T => (job T).val)
      (rawReplicaPriority os x (fun T => replica (job T) T))) →
    ∀ j, StrictMono (fun i : Fin (length j) => x (key ⟨j,i⟩))

set_option maxHeartbeats 2100000 in
theorem decoded_mixed_numeric_numbering
    {m J W : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hF : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (ty : Fin m → Offer) (hTy : ∀ i, faceVerts (ty i) = L.birthVertices i)
    (os : List Offer) (hHost : ∀ i, ty i ∈ os)
    (job : Offer → Fin J) (replica : Fin J → Offer → Fin W) :
    ∃ q : NumberedMixedShape (F.mapNodes L.visibleShapeNode) M os job replica,
      q.nChain = Fintype.card (L.chainRootType M)*J ∧
      ∑ j, q.length j = (L.retainedBirths M).card := by
  classical
  let G := F.mapNodes L.visibleShapeNode
  let R := L.chainRootType M × Fin J
  let N := Fintype.card R
  let e : Fin N ≃ R := (Fintype.equivFin R).symm
  let seg (z : R) :=
    ((L.clockChains M ty z.1.val).filter (fun T => decide (job T = z.2))).reverse
  let lens (a : Fin N) := (seg (e a)).length
  let kind (a : (Σ j, Fin (lens j))) := (seg (e a.1)).get a.2
  have hMem (z : R) (T : Offer) :
      T ∈ seg z ↔ T ∈ L.clockChains M ty z.1.val ∧ job T = z.2 := by
    simp [seg]
  have hKind (a : (Σ j, Fin (lens j))) :
      kind a ∈ L.clockChains M ty (e a.1).1.val ∧ job (kind a) = (e a.1).2 :=
    (hMem _ _).mp (List.get_mem _ _)
  have hHost' (a : (Σ j, Fin (lens j))) : kind a ∈ os.toFinset := by
    obtain ⟨i,_,h,_⟩ := L.clockChains_via_birth M ty (hKind a).1
    rw [← h]
    exact List.mem_toFinset.mpr (hHost i)
  have hInj : Function.Injective kind := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    have ha := hKind ⟨r,i⟩
    have hb := hKind ⟨s,j⟩
    rw [← h] at hb
    have hRoot : (e r).1 = (e s).1 := by
      by_contra hn
      exact List.disjoint_left.mp
        (L.clockChains_disjoint M ty hTy (e r).1.property (e s).1.property
          (fun hh => hn (Subtype.ext hh))) ha.1 hb.1
    have hJob : (e r).2 = (e s).2 := ha.2.symm.trans hb.2
    have hr : r = s := e.injective (Prod.ext hRoot hJob)
    subst s
    have hN : (seg (e r)).Nodup := by
      rw [show seg (e r) = ((L.clockChains M ty (e r).1.val).filter
        (fun T => decide (job T = (e r).2))).reverse by rfl,List.nodup_reverse]
      exact (List.filter_sublist).nodup (L.clockChains_nodup M ty hTy _)
    have hij : i = j := (List.Nodup.get_inj_iff hN).mp h
    subst j
    rfl
  let f (a : (Σ j, Fin (lens j))) : OfferType os × Fin W :=
    (⟨kind a,hHost' a⟩,replica (job (kind a)) (kind a))
  let key : (Σ j, Fin (lens j)) ↪ OfferType os × Fin W :=
    ⟨f,fun a b h => hInj (congrArg (fun P : OfferType os × Fin W => P.1.val) h)⟩
  have hBan := L.shapeBan_eq M F hF hOrient ty hTy
  have hIn (a : (Σ j, Fin (lens j))) : (key a).1.val ∈ G.shapeBan := by
    change kind a ∈ (F.mapNodes L.visibleShapeNode).shapeBan
    rw [hBan]
    obtain ⟨i,hi,h,_⟩ := L.clockChains_via_birth M ty (hKind a).1
    exact Finset.mem_image.mpr ⟨i,hi,h⟩
  have hOnto (T : Offer) (hT : T ∈ G.shapeBan) : ∃ a, (key a).1.val = T := by
    change T ∈ (F.mapNodes L.visibleShapeNode).shapeBan at hT
    rw [hBan] at hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨r,hr,hM⟩ := L.all_retained_clock_covered M ty hi
    let R₀ : R := (⟨r,hr⟩,job (ty i))
    let a := e.symm R₀
    have hS : ty i ∈ seg (e a) := by
      rw [Equiv.apply_symm_apply]
      exact (hMem _ _).mpr ⟨hM,rfl⟩
    obtain ⟨b,hb,hEq⟩ := List.mem_iff_getElem.mp hS
    exact ⟨⟨a,⟨b,hb⟩⟩,hEq⟩
  have hOrder (x : OfferType os × Fin W → ℝ)
      (hX : G.shapeClockOrder M (mixedLexClock (fun T => (job T).val)
        (rawReplicaPriority os x (fun T => replica (job T) T))))
      (j : Fin N) : StrictMono (fun i : Fin (lens j) => x (key ⟨j,i⟩)) := by
    let C := rawReplicaPriority os x (fun T => replica (job T) T)
    have hBase := decoded_mixed_job_piece_clock_order L M F hF hOrient ty hTy
      (fun T => (job T).val) C hX (e j).1 (e j).2.val
    have hFilter : (fun T : Offer => decide ((job T).val = (e j).2.val)) =
        (fun T : Offer => decide (job T = (e j).2)) := by
      funext T
      simp only [Fin.val_inj]
    rw [hFilter] at hBase
    have hSorted : (seg (e j)).Pairwise (fun a b => C a < C b) := by
      unfold seg
      rw [List.pairwise_reverse]
      exact hBase
    intro a b hab
    have hh := (List.pairwise_iff_get.mp hSorted) a b hab
    change C (kind ⟨j,a⟩) < C (kind ⟨j,b⟩) at hh
    rw [show C (kind ⟨j,a⟩) = x (key ⟨j,a⟩) from
      rawReplicaPriority_on_type os x _ (key ⟨j,a⟩).1,
      show C (kind ⟨j,b⟩) = x (key ⟨j,b⟩) from
        rawReplicaPriority_on_type os x _ (key ⟨j,b⟩).1] at hh
    exact hh
  refine ⟨⟨N,lens,key,hInj,hIn,hOnto,fun _ => rfl,hOrder⟩,by simp [N,R],?_⟩
  let emb : (Σ j, Fin (lens j)) → {T // T ∈ G.shapeBan} := fun a => ⟨(key a).1.val,hIn a⟩
  have hBij : Function.Bijective emb :=
    ⟨fun _ _ h => hInj (congrArg Subtype.val h),fun z => by
      obtain ⟨a,ha⟩ := hOnto z.val z.property
      exact ⟨a,Subtype.ext ha⟩⟩
  have hh := Fintype.card_congr (Equiv.ofBijective emb hBij)
  rw [Fintype.card_sigma] at hh
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  change (∑ j : Fin N, lens j) = _
  rw [hh]
  change ((F.mapNodes L.visibleShapeNode).shapeBan).card = _
  rw [hBan]
  exact Finset.card_image_of_injective _ (L.birthType_injective ty hTy)

end
end JSP960.TrueFourCycle

