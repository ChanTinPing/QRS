module

public import Response.SATGraph.OmitRole
public import Response.SATGraph.KeepList
public import Response.SATGraph.SideLaw
@[expose] public section

/-!
# Reading a full trial in the observer's order

These reindexings are on public alphabets. The fresh public mark,
old public label, address history and printed graph need not appear
in the same order in the two physical samplers.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph.Window

variable {A I S L W U V J : Type} {rev : A → A} {k : ℕ}
    [Fintype W] [Fintype U] [Fintype V] [Fintype J]
    [Fintype S] [Fintype L]
    (M : Window rev I S L W U V J k) (μ : Probe.Law J) (t : ℕ)

omit [Fintype L] in
theorem read_bigger (F : Transcript J t × Graph (S ⊕ Fin k) → ℝ) :
    avg (M.bigger μ t) F =
      avg M.base (fun w => avg (pins μ M.query t w) (fun v =>
        avg M.add.law (fun u =>
          (M.pool w).growing (M.add.word u) (fun G => F (v,G))))) := by
  let := M.add_ok
  simp only [bigger,wire,Printing.printLaw,avg_mix,avg_joint,avg_push,Pairing.growing_eq]
  simp only [M.grows,M.common]

theorem read_repaired (F : Transcript J t × Graph S × (L → S × S) → ℝ) :
    let := M.repair_ok
    avg (M.repaired μ t) F =
      avg M.base (fun w => avg (pins μ M.query t w) (fun v =>
        avg M.repair.law (fun u =>
          avg (uniform ((M.pool w).Attachment (M.repair.word u)))
            fun d => F (v,Graph.stitch M.layout (M.pool w).adj d.old)))) := by
  let := M.repair_ok
  simp only [repaired,wire,Printing.printLaw,avg_mix,avg_joint,avg_push]
  simp only [M.patches,M.common]

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    {W' U' V' : X → Type} [∀ x, Fintype (W' x)] [∀ x, Fintype (U' x)] [∀ x, Fintype (V' x)]
    (Q : ∀ x : X, Window rev I S L (W' x) (U' x) (V' x) J k)
    (q : Probe.Law X) (lab : X → Y)

def showBig (e : (Y × Transcript J t × Graph (S ⊕ Fin k)) ≃ T) :=
  push (announce q lab (fun x => (Q x).bigger μ t)) e

def showSmall (e : (Y × Transcript J t × Graph S × (L → S × S)) ≃ T) :=
  push (announce q lab (fun x => (Q x).repaired μ t)) e

omit [Fintype L] in
theorem avg_big (e : (Y × Transcript J t × Graph (S ⊕ Fin k)) ≃ T) (F : T → ℝ) :
    avg (showBig μ t Q q lab e) F =
      avg q (fun x => avg (Q x).base (fun w => avg (pins μ (Q x).query t w) (fun v =>
        avg (Q x).add.law (fun u =>
          ((Q x).pool w).growing ((Q x).add.word u) (fun G => F (e (lab x,v,G))))))) := by
  simp only [showBig,announce,avg_push,avg_joint,read_bigger]

theorem avg_small (e : (Y × Transcript J t × Graph S × (L → S × S)) ≃ T) (F : T → ℝ) :
    letI : ∀ x w u, Nonempty (((Q x).pool w).Attachment ((Q x).repair.word u)) :=
      fun x => (Q x).repair_ok
    avg (showSmall μ t Q q lab e) F =
      avg q (fun x => avg (Q x).base (fun w => avg (pins μ (Q x).query t w) (fun v =>
        avg (Q x).repair.law (fun u =>
          avg (uniform (((Q x).pool w).Attachment ((Q x).repair.word u)))
            fun d => F (e (lab x,v,Graph.stitch (Q x).layout ((Q x).pool w).adj d.old)))))) := by
  simp only [showSmall,announce,avg_push,avg_joint,read_repaired]

theorem readout_step [Fintype I] [Nonempty I]
    {B R : ℕ → Type} [bigInst : ∀ i, Fintype (B i)] [smInst : ∀ i, Fintype (R i)]
    (eB : ∀ i, (Y × Transcript J i × Graph (S ⊕ Fin k)) ≃ B i)
    (eR : ∀ i, (Y × Transcript J i × Graph S × (L → S × S)) ≃ R i)
    (hid : ∀ x x', lab x = lab x' → (Q x).graph = (Q x').graph → x = x')
    {D : ℝ} (cover : ∀ x b, Covers μ (Q x).query (uniform I)
      (fun i => (Q x).table.tests (Q x).word (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (N : ℕ) {ε C r : ℝ} (hε : 0 ≤ ε)
    (hc : (Fintype.card I:ℝ)^k ≤ C)
    (hb : ∀ x u, normalizer p ((Q x).add.packet.request u) ≤ C)
    (hr' : ∀ x u, normalizer p ((Q x).repair.packet.request u) ≤ C) (hr : 0 < r) :
    4*ε^3 * (∑ i ∈ range N,
      (Profile.entropy (showSmall μ i Q q lab (eR i)) -
       Profile.entropy (showBig μ i Q q lab (eB i)))) ≤
    avg q (fun x => (Q x).bill μ p N ε D C r) := by
  simp only [showSmall,showBig,entropy_relabel]
  exact observed_step Q q lab hid μ cover p hp N hε hc hb hr' hr

end Response.SATGraph.Window
