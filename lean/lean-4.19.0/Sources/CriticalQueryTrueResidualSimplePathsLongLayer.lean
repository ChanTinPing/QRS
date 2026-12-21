module

public import CriticalQueryTrueResidualSimplePathsForkPrefix
public import CriticalQueryTrueResidualSimplePathsFocusBoundaries
@[expose] public section

/-! Count a complete class of fork witnesses at any retained lengths.
The same early prefix indexes one deterministic boundary roster; only
the fixed late length enters the rooted-chart constant. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition LongBin SeedAndAncestors PathLayout RareCover
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

open ManySpines

/-- Factor out the old-word catalogue even when the two live roots
are distinct (then their shared segment has length zero). -/
theorem p3_late_layer_card
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c r : Call R g os L) (hc : Regular (physicalCall c)) (hr : Regular (physicalCall r))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b e ell : ℕ) (hL : ell≤a+b+e) (hRoots : c=r ∨ a=0)
    (W : Finset (DegreeForkWords os))
    (hW : ∀ v∈W,v.1∈routes c a ∧ v.2.1∈routes (follow c v.1) b ∧ v.2.2∈routes (follow r v.1) e)
    (Q : ℝ) (hQ : 0≤Q)
    (hLate : ∀ v,
      (((W.filter (fun x=>degreeForkClip (a+b+e-ell) x=v)).image
        (fun x=>((degreeForkConcat x).drop (a+b+e-ell)).map Subtype.val)).card:ℝ)≤Q) :
    (W.card:ℝ)≤(2*(M:ℝ))^(a+b+e-ell)*Q := by
  classical
  let k := a+b+e-ell
  let C := p3ForkPrefixes c r (min k a) (min (k-a) b) (min (k-a-b) e)
  let clip := degreeForkClip (os:=os) k
  let S (v : DegreeForkWords os) := W.filter (fun x=>clip x=v)
  let f (v : DegreeForkWords os) := ((degreeForkConcat v).drop k).map Subtype.val
  have hLen (v : DegreeForkWords os) (hv : v∈W) : v.1.length=a ∧ v.2.1.length=b ∧ v.2.2.length=e :=
    ⟨route_length _ _ _ (hW _ hv).1,route_length _ _ _ (hW _ hv).2.1,route_length _ _ _ (hW _ hv).2.2⟩
  have hClip (v : DegreeForkWords os) (hv : v∈W) :
      clip v∈C ∧ (degreeForkConcat v).take k=degreeForkConcat (clip v) := by
    obtain ⟨ha,hb,he⟩:=hLen v hv
    obtain ⟨h1,_,_,h2,_⟩:=p3_fork_clipped_prefix c r v.1 v.2.1 v.2.2
      (ha.symm ▸ (hW _ hv).1) (hb.symm ▸ (hW _ hv).2.1) (he.symm ▸ (hW _ hv).2.2) k
    simp only [degree_take_min_length] at h1 h2
    refine ⟨?_,?_⟩
    · simpa only [clip,C,degreeForkClip,ha,hb,he,degree_take_min_length] using h1
    · simpa only [clip,degreeForkClip,degreeForkConcat,degree_take_min_length] using h2
  have hSplit : W⊆C.biUnion S := by
    intro v hv
    exact mem_biUnion.mpr ⟨clip v,(hClip v hv).1,mem_filter.mpr ⟨hv,rfl⟩⟩
  have hCount (v : DegreeForkWords os) (_hv : v∈C) : ((S v).card:ℝ)≤Q := by
    have hInject : Set.InjOn f ↑(S v) := by
      intro x hx y hy heq
      obtain ⟨hx,hxv⟩:=mem_filter.mp (show x∈S v from hx)
      obtain ⟨hy,hyv⟩:=mem_filter.mp (show y∈S v from hy)
      have h1 := (hClip x hx).2
      have h2 := (hClip y hy).2
      rw [hxv] at h1
      rw [hyv] at h2
      have hDrop : (degreeForkConcat x).drop k=(degreeForkConcat y).drop k :=
        List.map_injective_iff.mpr Subtype.val_injective heq
      apply degree_fork_concat_inj_at_lengths a b x y ⟨(hLen _ hx).1,(hLen _ hx).2.1⟩
        ⟨(hLen _ hy).1,(hLen _ hy).2.1⟩
      rw [←List.take_append_drop k (degreeForkConcat x),←List.take_append_drop k (degreeForkConcat y),
        h1,h2,hDrop]
    have h := hLate v
    change (((S v).image f).card:ℝ)≤Q at h
    rw [card_image_of_injOn hInject] at h
    exact h
  have hC := p3_fork_prefixes_actual_card hw c r hc hr M hM (min k a) (min (k-a) b) (min (k-a-b) e)
      (hRoots.imp id (fun h=>by simp [h]))
  have hA : min k a+min (k-a) b+min (k-a-b) e=k := by
    dsimp only [k] at *
    omega
  rw [hA] at hC
  calc
    _≤((C.biUnion S).card:ℝ) := by exact_mod_cast card_le_card hSplit
    _≤∑ v∈C,((S v).card:ℝ) := by
      rw [←Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _≤(C.card:ℝ)*Q := by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hCount)
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ hQ
      simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,k] using
        (show (C.card:ℝ)≤(((2*M)^k:ℕ):ℝ) by exact_mod_cast hC)

#print axioms p3_late_layer_card
end
end JSP960.TerminalDegreeAdaptive

