module

public import Response.ERLower.PairMark
public import Response.ERLower.SingleStage
@[expose] public section

/-! Genuine whole-list guarded words. Reindexing the list and
physically flipping ports preserve the hidden weight, provided
the iid requests and the guard have the corresponding symmetry. -/
open scoped Classical
open Finset Fintype Equiv Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
  {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)

namespace SingleStage

theorem prefix_cross :
    prefixLaw B.q B.requests m=joint B.q (fun _ => iid B.requests (Fin m)) := by
  apply law_ext
  intro f
  simp [prefixLaw,avg_mix,avg_push,avg_joint]

structure Symmetry where
  request : Perm (Fin m → A)
  slots : Perm (Fin m × Bool)
  guard : ∀ z, B.event z ↔ B.event (z.1,request z.2)
  letters : ∀ r i,asks rev r (slots i)=asks rev (request r) i
  opposite : ∀ i,slots (switchEnd i)=switchEnd (slots i)
  request_weight : ∀ a,(iid B.requests (Fin m)).w (request a)=(iid B.requests (Fin m)).w a

def endpoints (w : B.Hidden) : (Fin m×Bool) ↪ S := ⟨w.2.old,w.2.inj⟩

theorem endpoints_graph (w : B.Hidden) :
    physicalGraph (B.endpoints w)=(B.state w).adj := by
  funext x y
  apply propext
  change (∃ j b,w.2.old (j,b)=x ∧ w.2.old (j,!b)=y) ↔
    (False ∨ ∃ j b,w.2.old (j,b)=x ∧ w.2.old (j,!b)=y)
  rw [false_or]

namespace Symmetry

variable (C : B.Symmetry)

def shiftPrefix : Perm B.Prefix :=
  Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl Z) C.request) C.guard

def lensAt (z : B.Prefix) : OrderLens rev z.val.2 (C.shiftPrefix B z).val.2 :=
  ⟨C.slots,C.letters z.val.2,C.opposite⟩

def shiftHidden : Perm B.Hidden :=
  Equiv.sigmaCongr (C.shiftPrefix B) fun z =>
    (C.lensAt B z).commute (blank rev (B.words z.val.1))

theorem prefix_same (z : B.Prefix) :
    (select (prefixLaw B.q B.requests m) B.event B.positive).w (C.shiftPrefix B z) =
      (select (prefixLaw B.q B.requests m) B.event B.positive).w z := by
  let f := prefixLaw B.q B.requests m
  have he : f.w (C.shiftPrefix B z).val=f.w z.val := by
    unfold f
    rw [B.prefix_cross]
    exact congrArg (fun a => B.q.w z.val.1*a) (C.request_weight z.val.2)
  change f.w (C.shiftPrefix B z).val*_ = f.w z.val*_
  rw [he]

theorem hidden_same (w : B.Hidden) :
    B.original.w (C.shiftHidden B w)=B.original.w w := by
  have hi := card_congr ((C.lensAt B w.1).commute (blank rev (B.words w.1.val.1)))
  change (select _ _ B.positive).w (C.shiftPrefix B w.1)*(card (B.Injection (C.shiftPrefix B w.1)):ℝ)⁻¹ =
    (select _ _ B.positive).w w.1*(card (B.Injection w.1):ℝ)⁻¹
  change card (B.Injection w.1)=card (B.Injection (C.shiftPrefix B w.1)) at hi
  rw [C.prefix_same B w.1,← hi]

theorem hidden_read (w : B.Hidden) : B.raw (C.shiftHidden B w)=B.raw w := rfl

theorem hidden_graph (w : B.Hidden) :
    (B.state (C.shiftHidden B w)).adj=(B.state w).adj := by
  exact congrArg Pairing.adj ((C.lensAt B w.1).sew_stays (blank rev (B.words w.1.val.1)) w.2 B.hr)

theorem hidden_endpoints (w : B.Hidden) :
    B.endpoints (C.shiftHidden B w)=C.slots.toEmbedding.trans (B.endpoints w) :=
  Function.Embedding.ext (by intro i; rfl)

theorem exchange_records {O : Type} (read : B.Hidden → O)
    (hr : ∀ w,read (C.shiftHidden B w)=read w)
    (F : O → ((Fin m×Bool) ↪ S) → ℝ) :
    avg B.original (fun w => F (read w) (C.slots.toEmbedding.trans (B.endpoints w))) =
      avg B.original (fun w => F (read w) (B.endpoints w)) := by
  unfold avg
  conv_rhs => rw [← Equiv.sum_comp (C.shiftHidden B)]
  simp only [C.hidden_same B,hr,C.hidden_endpoints B]

end Symmetry

def reorderRequests (g : Perm (Fin m)) : Perm (Fin m → A) where
  toFun r := r ∘ g
  invFun r := r ∘ g.symm
  left_inv := by intro r; funext j; simp
  right_inv := by intro r; funext j; simp

def reorderSymmetry (g : Perm (Fin m))
    (hg : ∀ z : Z × (Fin m → A),B.event z ↔ B.event (z.1,z.2 ∘ g)) :
    B.Symmetry where
  request := reorderRequests g
  slots := Equiv.prodCongr g (Equiv.refl Bool)
  guard := hg
  letters r := (reindexLens (rev:=rev) r g).letters
  opposite := by rintro ⟨j,b⟩; rfl
  request_weight r := by
    change (∏ i, B.requests.w (r (g i))) = ∏ i, B.requests.w (r i)
    exact Equiv.prod_comp g (fun i => B.requests.w (r i))

def flipRequests (f : Fin m → Bool) : Perm (Fin m → A) where
  toFun r := flipLabel (rev:=rev) r f
  invFun r := flipLabel (rev:=rev) r f
  left_inv := by intro r; funext i; cases hf : f i <;> simp [flipLabel,hf,B.hr (r i)]
  right_inv := by intro r; funext i; cases hf : f i <;> simp [flipLabel,hf,B.hr (r i)]

def flipSymmetry (f : Fin m → Bool) (pRev : ∀ a,B.requests.w (rev a)=B.requests.w a)
    (hf : ∀ z : Z × (Fin m → A),B.event z ↔ B.event (z.1,flipLabel (rev:=rev) z.2 f)) :
    B.Symmetry where
  request := B.flipRequests f
  slots := flipEnds f
  guard := hf
  letters r := (flipLens r f B.hr).letters
  opposite := by
    rintro ⟨j,b⟩
    cases h : f j <;> cases b <;> simp [flipEnds,switchEnd,h]
  request_weight r := by
    change (∏ i,B.requests.w ((B.flipRequests f r) i))=∏ i,B.requests.w (r i)
    apply Finset.prod_congr rfl
    intro i _
    cases q : f i <;> simp [flipRequests,flipLabel,q,pRev]


def widenFlip {I : Type} (e : I ↪ Fin m) (b : I→Bool) (j : Fin m) : Bool :=
  if he : ∃ i,e i=j then b he.choose else false

theorem widen_here {I : Type} (e : I ↪ Fin m) (b : I→Bool) (i : I) :
    widenFlip e b (e i)=b i := by
  unfold widenFlip
  rw [dite_eq_left (show ∃ j,e j=e i from ⟨i,rfl⟩)]
  congr 1
  exact e.injective ((show ∃ j,e j=e i from ⟨i,rfl⟩).choose_spec)

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]

def markBase (read : Z → O) (w : B.Hidden) :=
  (read (B.raw w),(B.state w).adj)

theorem anchor_base (C : B.Symmetry) (read : Z → O) (w : B.Hidden) :
    B.markBase read (C.shiftHidden B w)=B.markBase read w :=
  Prod.ext (congrArg read (C.hidden_read B w)) (C.hidden_graph B w)

theorem whole_list_mark_entropy (read : Z → O) (e : I ↪ Fin m)
    (pRev : ∀ a,B.requests.w (rev a)=B.requests.w a)
    (hg : ∀ g : Perm (Fin m), ∀ z : Z×(Fin m→A),B.event z ↔ B.event (z.1,z.2 ∘ g))
    (hf : ∀ f : Fin m→Bool, ∀ z : Z×(Fin m→A), B.event z ↔
      B.event (z.1,flipLabel (rev:=rev) z.2 f)) :
    Profile.entropy (push B.original (physicalTicket (B.markBase read) B.endpoints e)) =
      Profile.entropy (push B.original (B.markBase read))+
        Real.log (card (I ↪ Fin m))+(card I:ℝ)*Real.log 2 := by
  apply actual_mark_entropy
  · intro v w h
    rw [B.endpoints_graph,B.endpoints_graph]
    simpa only [markBase] using congrArg Prod.snd h
  · intro g F
    exact (B.reorderSymmetry g (hg g)).exchange_records B (B.markBase read) (B.anchor_base _ read) F
  · intro b f
    let b' := widenFlip e b
    let C := B.flipSymmetry b' pRev (hf b')
    let F (y : O × Graph S) (d : (Fin m×Bool) ↪ S) : ℝ :=
      f (y,fun i => (d (e i,false),d (e i,true)))
    have hh := C.exchange_records B (B.markBase read) (B.anchor_base C read) F
    refine Eq.trans ?_ hh
    apply congrArg (avg _)
    funext w
    apply congrArg f
    refine Prod.ext rfl ?_
    funext i
    have he : b' (e i)=b i := widen_here e b i
    change displayMark (B.endpoints w (e i,false),B.endpoints w (e i,true)) (b i) =
      (B.endpoints w (e i,if b' (e i) then true else false),
       B.endpoints w (e i,if b' (e i) then false else true))
    rw [he]
    cases b i <;> rfl


theorem inventory_mark_entropy {b : ℕ} (read : Z → O) (e : Fin b ↪ Fin m)
    (pRev : ∀ a,B.requests.w (rev a)=B.requests.w a)
    (good : Z → (A→ℕ) → Prop)
    (guard : ∀ z,B.event z ↔ good z.1 (demand rev (asks rev z.2))) :
    Profile.entropy (push B.original (physicalTicket (B.markBase read) B.endpoints e)) =
      Profile.entropy (push B.original (B.markBase read))+singleMarks m b := by
  have h₁ (g : Perm (Fin m)) (z : Z × (Fin m→A)) :
      B.event z ↔ B.event (z.1,z.2 ∘ g) := by
    rw [guard,guard]
    have eq : demand rev (asks rev z.2)=demand rev (asks rev (z.2 ∘ g)) :=
      funext ((reindexLens (rev:=rev) z.2 g).same_demand)
    exact ⟨fun a => eq ▸ a,fun a => eq.symm ▸ a⟩
  have h₂ (f : Fin m→Bool) (z : Z × (Fin m→A)) :
      B.event z ↔ B.event (z.1,flipLabel (rev:=rev) z.2 f) := by
    rw [guard,guard]
    have eq : demand rev (asks rev z.2)=demand rev (asks rev (flipLabel (rev:=rev) z.2 f)) :=
      funext ((flipLens z.2 f B.hr).same_demand)
    exact ⟨fun a => eq ▸ a,fun a => eq.symm ▸ a⟩
  calc
    _ = Profile.entropy (push B.original (B.markBase read))+
        Real.log (card (Fin b ↪ Fin m))+(card (Fin b):ℝ)*Real.log 2 :=
          B.whole_list_mark_entropy read e pRev h₁ h₂
    _ = _ := by simp only [Fintype.card_embedding_eq,Fintype.card_fin,singleMarks,logMarks]; ring

end SingleStage
end Response.ERLower

#print axioms Response.ERLower.SingleStage.Symmetry.exchange_records

#print axioms Response.ERLower.SingleStage.whole_list_mark_entropy

#print axioms Response.ERLower.SingleStage.inventory_mark_entropy
