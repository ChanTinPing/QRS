module

public import CriticalQueryReferenceVisibleReport
public import CriticalQueryTrueBatchKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section

theorem reference_event_as_pathMean {Z : Type*} [Fintype Z] (p : FiniteLaw Z) (A : Z→Prop) [DecidablePred A] :
    eventProb p A=pathMean p (fun z => if A z then (1:ℝ) else 0) := by
  classical
  unfold eventProb pathMean
  apply sum_congr rfl
  intro z _
  by_cases hz : A z <;> simp [hz]

theorem reference_event_mapLaw {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : FiniteLaw X) (f : X→Y) (E : Y→Prop) :
    eventProb (mapLaw p f) E=eventProb p (E∘f) := by
  classical
  rw [reference_event_as_pathMean,reference_event_as_pathMean,FixedSample.pathMean_mapLaw]
  rfl

theorem reference_pi_site_reindex {A B X : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype X] (f : A≃B) (p : FiniteLaw X) (J : (B→X)→Prop) :
    eventProb (piLaw (fun _ : A => p)) (fun w => J (w∘f.symm))=
      eventProb (piLaw (fun _ : B => p)) J := by
  classical
  let e : (A→X)≃(B→X) :=
    ⟨fun w => w∘f.symm,fun w => w∘f,by intro w; funext a; simp,by intro w; funext b; simp⟩
  unfold eventProb
  apply Fintype.sum_equiv e
  intro w
  have hM : (piLaw (fun _ : A => p)).mass w=(piLaw (fun _ : B => p)).mass (e w) :=
    Fintype.prod_equiv f (fun a => p.mass (w a)) (fun b => p.mass (w (f.symm b)))
      (fun a => by simp)
  change (if J (e w) then _ else _)=(if J (e w) then _ else _)
  rw [hM]

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The reference Poisson comparison applies to the actual ER
visible row, not an independently generated stand-in. The pinned earlier
marks may be arbitrary actual discovered-to-discovered reads. Both the
birth slots and old-rank marks are genuine labelled edges before
projecting out their labels. -/
theorem reference_fifo_physical_visible_conditional
    (R : Finset V) (roots : List V) (cap n W : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1) (x : Finset V→Bool)
    (M : Finset (Finset V)) (A D : Finset V) (v : V) (hv : v∉D) (bin : ↥D→J) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let p := bitField (E:=Finset V) q hp.le hq.le
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart ∧
      ∀ e∈M,y e=x e
    let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    let Wrow (y : Finset V→Bool) :=
      referenceVisibleReport bin W A.card (fun i z => y {(I.symm i).val,referenceMarkEndpoint v D z})
    t.scan=none → (∀ e∈M,e⊆t.found) → Disjoint A t.found → insert v D⊆t.found →
    Disjoint A t.processed → Disjoint (insert v D) t.processed →
    ∀ E : (Option J→Option (Fin (W+2)))→Prop,
      eventProb p (fun y => Z y∧E (Wrow y)) / eventProb p Z =
        eventProb (referenceVisibleReportLaw bin q hp.le hq.le W A.card) E := by
  dsimp only
  intro hScan hM hA hD hAP hDP E
  let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let E₁ (w : Fin A.card→Option (↥D)→Bool) := E (referenceVisibleReport bin W A.card w)
  have H := reference_fifo_physical_marked_row_product R roots cap n q hp hq x M A D v hv
    hScan hM hA hD hAP hDP (fun w => E₁ (w∘I.symm))
  change _=eventProb (referenceVisibleReportLaw bin q hp.le hq.le W A.card) E
  refine H.trans ?_
  rw [reference_pi_site_reindex I,referenceVisibleReportLaw,reference_event_mapLaw]
  rfl

end
end JSP960.CriticalQuery.Reference
