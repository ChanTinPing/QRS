module


public import BookPrivateCavitySameMStaticPositiveOverlapCertificate
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {U V W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]

theorem deterministic_positive_overlap_certificate
    (f : U↪V) (g : W↪V) (E : Finset (U×U)) (F : Finset (W×W))
    (a : U→ℕ) (b : W→ℕ) (z : W) (hz : g z∈Finset.univ.map f) (hZero : b z=0)
    (hEord : ∀ e∈E,a e.1<a e.2) (hFord : ∀ e∈F,b e.1<b e.2)
    (hEdeg : ∀ u,(E.filter (fun e=>e.2=u)).card≤2)
    (hFdeg : ∀ w,(F.filter (fun e=>e.2=w)).card≤2) :
    let t := ((Finset.univ.map f) ∩ (Finset.univ.map g)).card
    ∃ H : Finset (V×V), ∃ r : V→ℕ,
      E.card+F.card-2*(t-1)≤H.card ∧
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) ∧
      (∀ e∈H,r e.1<r e.2) ∧
      H ⊆ E.map (positiveEdgeEmbedding f) ∪ F.map (positiveEdgeEmbedding g) := by
  classical
  let Z := E.map (positiveEdgeEmbedding f) ∪ F.map (positiveEdgeEmbedding g)
  let A (x y : V) := decide ((x,y)∈Z)
  obtain ⟨H,r,hc,hd,hA⟩ := positiveEmbedded_common_overlap_certificate A f g E F a b z hz hZero
    hEord hFord hEdeg hFdeg (fun e he=>decide_eq_true (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e,he,rfl⟩)))
      (fun e he=>decide_eq_true (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e,he,rfl⟩)))
  refine ⟨H,r,hc,hd,fun e he=>(hA e he).2,?_⟩
  intro e he
  exact of_decide_eq_true (hA e he).1

noncomputable def positiveHostHit {V : Type*} (A : V→V→Bool) (H : Finset (V×V)) : Bool := by
  classical
  exact decide (∀ e∈H,A e.1 e.2=true)

theorem positiveHostHit_union_true {V : Type*} [DecidableEq V] (A : V→V→Bool)
    (H J : Finset (V×V)) :
    positiveHostHit A (H∪J)=true ↔ positiveHostHit A H=true ∧ positiveHostHit A J=true := by
  classical
  simp only [positiveHostHit,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun e he=>h e (Finset.mem_union_left _ he),fun e he=>h e (Finset.mem_union_right _ he)⟩
  · rintro ⟨h,j⟩ e he
    exact (Finset.mem_union.mp he).elim (h e) (j e)

theorem positiveHostHit_single_overlap_bound {Ω : Type*} [Fintype Ω]
    (A : Ω→V→V→Bool) (P : Ω→ℝ) (hP : ∀ x,0≤P x)
    (E F : Finset (V×V)) (r : ℕ)
    (H : Finset (V×V)) (hSub : H⊆E∪F) (hCard : r≤H.card)
    (rnk : V→ℕ) (hRank : ∀ e∈H,rnk e.1<rnk e.2)
    (hDeg : ∀ v,(H.filter (fun e=>e.2=v)).card≤2)
    (q : ℝ) (hT4 : ∀ H : Finset (V×V),r≤H.card →
      (∃ rank : V→ℕ,∀ e∈H,rank e.1<rank e.2) →
      (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
      weightedTest P (fun x=>positiveHostHit (A x) H)≤q) :
    weightedTest P (fun x=>positiveHostHit (A x) E && positiveHostHit (A x) F) ≤ q := by
  classical
  refine (weightedTest_mono P hP _ (fun x=>positiveHostHit (A x) H) ?_).trans (hT4 H hCard ⟨rnk,hRank⟩ hDeg)
  intro x hx
  have hx' := (positiveHostHit_union_true (A x) E F).mpr (Bool.and_eq_true_iff.mp hx)
  exact decide_eq_true (fun e he=>(of_decide_eq_true hx') e (hSub he))

end JSP960.BookPrivateCavity.SameM

