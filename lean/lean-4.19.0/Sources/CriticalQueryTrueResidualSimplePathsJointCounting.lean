module

public import CriticalQueryTrueResidualSimplePathsWordMass
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits ScaffoldClosure PriorCompetition PathLayout LongBin SeedAndAncestors
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

abbrev P3SeedWord (n : ℕ) (os : List Offer) := (Fin n×Fin n)×DegreeForkWords os

theorem p3_joint_short_bucket_count
    (a b c : ℕ) (σ D : ℝ) (z x : Fin n)
    (hD : 0≤D) (hp : 0≤t4CutP n)
    (W : Finset (P3SeedWord n os))
    (hLen : ∀ k∈W,k.2.1.length=a ∧ k.2.2.1.length=b)
    (hChart : ∀ k∈W,P3ShortWordChart g (a+b+c) σ D z x k.1.1.val k.1.2.val
      ((degreeForkConcat k.2).map Subtype.val)) :
    (W.card:ℝ)≤((a+b+c+4:ℕ):ℝ)^(2*(a+b+c)+2)*(n:ℝ)^σ*
      ((n:ℝ)^2*(t4CutP n)^3)*D^(a+b+c)*t4CutP n := by
  let f (k : P3SeedWord n os) :=
    (k.1.1.val,k.1.2.val,(degreeForkConcat k.2).map Subtype.val)
  have hI : Set.InjOn f ↑W := by
    intro i hi j hj he
    have h1 : (i.1.1).val=(j.1.1).val := congrArg (fun w : ℕ×ℕ×List Offer=>w.1) he
    have h2 : (i.1.2).val=(j.1.2).val := congrArg (fun w : ℕ×ℕ×List Offer=>w.2.1) he
    have h3 : (degreeForkConcat i.2).map Subtype.val=(degreeForkConcat j.2).map Subtype.val :=
      congrArg (fun w : ℕ×ℕ×List Offer=>w.2.2) he
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (degree_fork_concat_inj_at_lengths a b i.2 j.2
      (hLen i hi) (hLen j hj) ((List.map_injective_iff.mpr Subtype.val_injective) h3))
  have h := p3_short_labelled_word_count z x hD hp (W.image f) (by
    intro k hk
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hk
    exact hChart p hp)
  rwa [card_image_of_injOn hI] at h

theorem p3_joint_long_bucket_count
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b c s₀ : ℕ) (hS : s₀≤a+b+c) (hs₀ : 4≤s₀) (σ : ℝ) (w : Fin n)
    (S : Finset (Fin n×Fin n)) (W : Finset (P3SeedWord n os))
    (left right : (Fin n×Fin n)→Call Root g os L)
    (seed : (Fin n×Fin n)→Finset ℕ)
    (hSeed : ∀ q∈S,(seed q).card≤4 ∧ ∀ x∈seed q,x<n)
    (hReg : ∀ q∈S,Regular (physicalCall (left q)) ∧ Regular (physicalCall (right q)))
    (hRoot : ∀ q∈S,left q=right q ∨ a=0)
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (hWS : ∀ v∈W,v.1∈S)
    (hW : ∀ v∈W,v.2.1∈routes (left v.1) a ∧
      v.2.2.1∈routes (follow (left v.1) v.2.1) b ∧ v.2.2.2∈routes (follow (right v.1) v.2.1) c)
    (hChart : ∀ v∈W,
      let d := a+b+c-s₀
      let p := degreeForkClip d v.2
      P3LateWordChart g s₀ σ w (seed v.1∪p3WordVertices ((degreeForkConcat p).map Subtype.val))
        (p3TwoClippedFoci (left v.1) (right v.1) p) (((degreeForkConcat v.2).drop d).map Subtype.val)) :
    (W.card:ℝ)≤(S.card:ℝ)*(2*(M:ℝ))^(a+b+c-s₀)*
      ((2^8*3:ℝ)*(3*((a+b+c-s₀:ℕ):ℝ)+5)^2*(3*s₀+2:ℝ)^(3*s₀+2)*(n:ℝ)^σ) := by
  classical
  let F (q : Fin n×Fin n) := (W.filter (fun x=>x.1=q)).image Prod.snd
  let B := (2*(M:ℝ))^(a+b+c-s₀)*
      ((2^8*3:ℝ)*(3*((a+b+c-s₀:ℕ):ℝ)+5)^2*(3*s₀+2:ℝ)^(3*s₀+2)*(n:ℝ)^σ)
  have hCover : W⊆S.biUnion (fun q=>(F q).image (Prod.mk q)) := by
    intro i hi
    exact mem_biUnion.mpr ⟨i.1,hWS i hi,mem_image.mpr
      ⟨i.2,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩,Prod.eta _⟩⟩
  have hCount (q : Fin n×Fin n) (hq : q∈S) : ((F q).card:ℝ)≤B := by
    apply p3_true_prefix_late_layer_card hw (left q) (right q) (hReg q hq).1 (hReg q hq).2
      M hM a b c s₀ hS (hRoot q hq) hs₀ n σ w (seed q) (hSeed q hq).1 (hSeed q hq).2 hRange
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      obtain ⟨hi,he⟩:=mem_filter.mp hi
      rw [←he]
      exact hW i hi
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      obtain ⟨hi,he⟩:=mem_filter.mp hi
      rw [←he]
      exact hChart i hi
  have hB := card_biUnion_le (s:=S) (t:=fun q=>(F q).image (Prod.mk q))
  have h0 : W.card≤∑ q∈S,(F q).card :=
    ((card_le_card hCover).trans hB).trans (sum_le_sum fun _ _=>card_image_le)
  calc
    _≤∑ q∈S,((F q).card:ℝ) := by exact_mod_cast h0
    _≤(S.card:ℝ)*B := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hCount
    _=_ := by unfold B; ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines

