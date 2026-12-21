module

public import BookPrivateCavitySameMStaticPositiveRootTemplateAttachment
public import BookPrivateCavitySameMStaticPositiveT4Physical
@[expose] public section
namespace JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open Finset
open scoped BigOperators
noncomputable section
variable {L : Type*} [Fintype L] [DecidableEq L]

def t4RootedRoster {N : ℕ} (R : Finset L) (ρ : L→Fin N) : Finset (L→Fin N) :=
  univ.filter (fun f=>Function.Injective f ∧ ∀ j∈R,f j=ρ j)

def t4RootedSupport {N : ℕ} (E : Finset (L×L)) (f : L→Fin N) : Finset Edge :=
  E.image (fun e=>edge (f e.1).val (f e.2).val)

def t4RootedLabels {N : ℕ} (f : L→Fin N) : Finset (Fin N) := univ.image f

def t4RootedGeometryValid {N : ℕ} (U : Finset (Fin N)) (W : Finset Edge) : Prop :=
  ∀ w∈W,∃ x∈U,∃ y∈U,w=edge x.val y.val

omit [DecidableEq L] in
theorem t4_rooted_geometry_valid_step {N : ℕ} (U : Finset (Fin N)) (W : Finset Edge)
    (h : t4RootedGeometryValid U W) (E : Finset (L×L)) (f : L→Fin N) :
    t4RootedGeometryValid (U∪t4RootedLabels f) (W∪t4RootedSupport E f) := by
  intro w hw
  rcases mem_union.mp hw with hw|hw
  · obtain ⟨x,hx,y,hy,hxy⟩ := h w hw
    exact ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,hxy⟩
  · obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact ⟨f p.1,mem_union_right _ (mem_image_of_mem f (mem_univ _)),
      f p.2,mem_union_right _ (mem_image_of_mem f (mem_univ _)),rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem t4_rooted_resource_inj {N : ℕ} (E : Finset (L×L)) (rank : L→ℕ)
    (hRank : ∀ e∈E,rank e.1<rank e.2) (f : L→Fin N) (hF : Function.Injective f) :
    Set.InjOn (fun e : L×L=>edge (f e.1).val (f e.2).val) ↑E := by
  intro a ha b hb h
  rcases (t4_edge_eq_iff _ _ _ _).mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Prod.ext (hF (Fin.ext h1)) (hF (Fin.ext h2))
  · have a1 := hF (Fin.ext h1)
    have a2 := hF (Fin.ext h2)
    have hl := hRank a ha
    rw [a1,a2] at hl
    exact False.elim (lt_asymm hl (hRank b hb))

theorem t4_rooted_weighted_step {N : ℕ} (hN : 0<N)
    (R : Finset L) (ρ : L→Fin N) (E : Finset (L×L))
    (rank : L→ℕ) (hRank : ∀ e∈E,rank e.1<rank e.2)
    (B : ℕ) (hB : 1≤B) (p c : ℝ) (hp : 0<p) (hp1 : p≤1) (hc : 0<c)
    (hMin : ∀ D⊆univ \ R, c≤(N:ℝ)^D.card*p^(exposedTestEdges E R D).card)
    (V : Finset (Fin N)) (W : Finset Edge) (hv : V.card≤B)
    (hValid : t4RootedGeometryValid V W) :
    (∑ f∈t4RootedRoster R ρ,p^((t4RootedSupport E f)\W).card)≤
      (2:ℝ)^(univ \ R).card*(B:ℝ)^(univ \ R).card*(((N:ℝ)^(univ \ R).card*p^E.card)/c) := by
  classical
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  apply t4_weighted_template_attachments R V E W ρ (t4RootedRoster R ρ)
      (fun f e=>edge (f e.1).val (f e.2).val) B hB hv p _ hp.le hp1
  · intro f hf
    exact (mem_filter.mp hf).2.2
  · intro f hf
    exact t4_rooted_resource_inj E rank hRank f (mem_filter.mp hf).2.1
  · intro f _ e _ hw
    obtain ⟨a,ha,b,hb,hEq⟩ := hValid _ hw
    rcases (t4_edge_eq_iff _ _ _ _).mp hEq with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨(Fin.ext h1).symm ▸ ha,(Fin.ext h2).symm ▸ hb⟩
    · exact ⟨(Fin.ext h1).symm ▸ hb,(Fin.ext h2).symm ▸ ha⟩
  · intro J hJ
    simpa only [Fintype.card_fin] using t4_rooted_unbalanced_quotient R E (N:ℝ) p c hN0 hp hc hMin J hJ
def t4RootedTemplateCount {N : ℕ} (R : Finset L) (ρ : L→Fin N) (E : Finset (L×L))
    (g : Graph) : ℝ := rootedExtCount (t4RootedRoster R ρ) (t4RootedSupport E) g

def t4RootedAttachmentFactor (R : Finset L) (k : ℕ) : ℝ :=
  (2:ℝ)^(univ \ R).card*((1+k*Fintype.card L:ℕ):ℝ)^(univ \ R).card

theorem t4_guarded_rooted_unbalanced_tail {N : ℕ} (hN : 0<N)
    (R : Finset L) (ρ : L→Fin N) (E : Finset (L×L)) (rank : L→ℕ)
    (hRank : ∀ e∈E,rank e.1<rank e.2)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (steps : ℕ) (g : Graph) (k : ℕ)
    (p c S b : ℝ) (hp : 0<p) (hp1 : p≤1) (hc : 0<c) (hS : 0≤S) (hb : 0<b)
    (hMin : ∀ D⊆univ \ R,c≤(N:ℝ)^D.card*p^(exposedTestEdges E R D).card)
    (hSpread : ∀ W : Finset Edge,W.card≤k*E.card →
      guardedSeedSurvival T W good steps 0 g≤S*p^W.card) :
    guardedHostMean T good (fun H=>if b≤t4RootedTemplateCount R ρ E H then 1 else 0) steps 0 g≤
      S*(t4RootedAttachmentFactor R k*(((N:ℝ)^(univ \ R).card*p^E.card)/c)/b)^k := by
  classical
  let A := t4RootedRoster R ρ
  let F := fun f : L→Fin N=>t4RootedSupport E f
  let labels := fun f : L→Fin N=>t4RootedLabels f
  let Umax := 1+k*Fintype.card L
  let Q := t4RootedAttachmentFactor R k*(((N:ℝ)^(univ \ R).card*p^E.card)/c)
  have hQ : 0≤Q := by unfold Q t4RootedAttachmentFactor; positivity
  have ht (f : L→Fin N) : (F f).card≤E.card := card_image_le
  have hl (f : L→Fin N) : (labels f).card≤Fintype.card L :=
    (card_image_le (s:=(univ : Finset L))).trans_eq (card_univ)
  have H := rootedAttachWeight_iterate A F labels p Q hp.le hQ t4RootedGeometryValid Umax
    (Fintype.card L) (fun f _=>hl f) (fun U W f h _=>t4_rooted_geometry_valid_step U W h E f) ?_ k ∅ ∅
    (by simp [Umax]) (by simp [t4RootedGeometryValid])
  · have M := guardedSeedMomentSum_from_valid_spread A F T good steps 0 g p S (k*E.card) E.card
      (fun f _=>ht f) (fun _=>True) (fun _ _ _ _=>trivial)
      (fun W hW _=>hSpread W hW) k ∅ (by simp) trivial
    simp only [card_empty,pow_zero,mul_one,guardedSeedMomentSum_empty] at M
    have hP := guardedHostMean_markov_power T good (t4RootedTemplateCount R ρ E)
      (by intro H; unfold t4RootedTemplateCount rootedExtCount; positivity) b (S*Q^k) hb k steps 0 g
      (M.trans (mul_le_mul_of_nonneg_left H hS))
    change _≤S*(Q/b)^k
    rwa [div_pow,←mul_div_assoc]
  · intro U W hU hSize
    exact t4_rooted_weighted_step hN R ρ E rank hRank Umax (by unfold Umax; omega)
      p c hp hp1 hc hMin U W hSize hU
end
end JSP960.RemovalTerminalLaw
