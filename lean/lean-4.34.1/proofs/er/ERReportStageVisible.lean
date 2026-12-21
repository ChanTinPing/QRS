module

public import ERReportStageRoot
@[expose] public section

/-! A public macro degree can be fixed without changing the independent
ordered-request generator. The new SingleStage's original law is exactly
the old original law conditioned on that visible degree, not just a
prefix-law assertion. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {m h H : ℕ}

private theorem prefix_joint (q : Probe.Law Z) (p : Probe.Law A) :
    prefixLaw q p m = SATGraph.joint q (fun _ => iid p (Fin m)) := by
  apply law_ext
  intro F
  rw [prefixLaw,SATGraph.avg_mix,SATGraph.avg_joint]
  apply congrArg (avg q)
  funext z
  rw [avg_push]

theorem original_prefix_condition (q : Probe.Law Z) (p : Probe.Law A) (E : Z → Prop) :
    prefixLaw (after q (keep E)) p m =
      after (prefixLaw q p m) (keep (fun x => E x.1)) := by
  rw [prefix_joint,prefix_joint,joint_after]

theorem original_prefix_type_prob (q : Probe.Law Z) (p : Probe.Law A) (E : Z → Prop) :
    prob (prefixLaw q p m) (keep (fun x => E x.1)) = prob q (keep E) := by
  rw [prefix_joint]
  unfold prob
  rw [SATGraph.avg_joint]
  have ht : (fun z : Z => avg (iid p (Fin m)) (fun _ => (keep E).bit z)) =
    (keep E).bit := funext fun z => avg_const _ _
  exact congrArg (avg q) ht

private theorem stacked_after_left {I : Type} [Fintype I]
    {X : I → Type} [∀ i, Fintype (X i)] (q : Probe.Law I) (K : (i : I) → Probe.Law (X i))
    (E : I → Prop) :
    after (stacked q K) (keep (fun x => E x.1)) = stacked (after q (keep E)) K := by
  have hp : prob (stacked q K) (keep (fun x => E x.1)) = prob q (keep E) := by
    unfold prob
    rw [avg_stacked]
    apply congrArg (avg q)
    funext i
    change avg (K i) (fun _ => (keep E).bit i) = (keep E).bit i
    exact avg_const (K i) _
  apply law_weights
  intro w
  simp only [after,hp]
  split
  · simp only [stacked,keep]
    ring
  · rfl

private theorem keep_rate_swap {X : Type} [Fintype X] (q : Probe.Law X) (P G : X → Prop) :
    prob q (keep P) * prob (after q (keep P)) (keep G) =
      prob q (keep G) * prob (after q (keep G)) (keep P) := by
  rw [← rootRate_two_visible q P G,← rootRate_two_visible q G P]
  congr 1
  congr 1
  funext x
  exact propext and_comm

theorem typed_prefix_guard_loss {X : Type} [Fintype X] (q : Probe.Law X) (P G : X → Prop)
    (hp : 0 < prob q (keep P)) :
    bad (after q (keep P)) G ≤ bad q G / prob q (keep P) := by
  apply (le_div_iff₀ hp).2
  rw [mul_comm, show bad (after q (keep P)) G =
    prob (after q (keep P)) (flip (keep G)) by exact (Response.ER.Pins.opposite _ _).symm]
  change prob q (keep P) * avg (after q (keep P)) (flip (keep G)).bit ≤ bad q G
  rw [bayes]
  rw [show bad q G = prob q (flip (keep G)) from (Response.ER.Pins.opposite _ _).symm,
    show prob q (flip (keep G)) = avg q (flip (keep G)).bit from rfl]
  apply Probe.mono
  intro x
  exact mul_le_of_le_one_left ((flip (keep G)).nn x) ((keep P).le x)

private theorem after_select_order {X : Type} [Fintype X] (q : Probe.Law X) (P G : X → Prop)
    (hp : 0 < prob q (keep P)) (hg : bad q G < 1) (hg' : bad (after q (keep P)) G < 1) :
    after (select q G hg) (keep (fun x => P x.val)) = select (after q (keep P)) G hg' := by
  have hG : 0 < prob q (keep G) := by unfold bad at hg; linarith
  have hG' : 0 < prob (after q (keep P)) (keep G) := by unfold bad at hg'; linarith
  have same := keep_rate_swap q P G
  have pRate : prob (select q G hg) (keep (fun x => P x.val)) =
      prob (after q (keep G)) (keep P) := avg_select hg (keep P).bit
  have g : 0 < prob (select q G hg) (keep (fun x => P x.val)) := by
    rw [pRate]
    have hpos : 0 < prob q (keep G) * prob (after q (keep G)) (keep P) := by
      rw [← same]
      exact mul_pos hp hG'
    exact pos_of_mul_pos_right hpos hG.le
  apply law_weights
  intro x
  conv_lhs => rw [after,dite_eq_left g]
  change (((select q G hg).w x * (keep P).bit x.val) *
    (prob (select q G hg) (keep (fun x => P x.val)))⁻¹ =
    (after q (keep P)).w x.val * (prob (after q (keep P)) (keep G))⁻¹)
  rw [show (after q (keep P)).w x.val = (q.w x.val * (keep P).bit x.val) *
      (prob q (keep P))⁻¹ by rw [after,dite_eq_left hp]]
  change ((q.w x.val * (prob q (keep G))⁻¹) * (keep P).bit x.val) *
    (prob (select q G hg) (keep (fun x => P x.val)))⁻¹ = _
  rw [pRate]
  rw [show ((q.w x.val * (prob q (keep G))⁻¹) * (keep P).bit x.val) *
      (prob (after q (keep G)) (keep P))⁻¹ =
      (q.w x.val * (keep P).bit x.val) *
        ((prob q (keep G))*(prob (after q (keep G)) (keep P)))⁻¹ by
    field_simp [hG.ne', (pRate ▸ g).ne'],
    ← same]
  field_simp [hp.ne', hG'.ne']

variable (B : SingleStage rev Z Y S m h H) (T : Z → Prop)

def fixedVisibleStage (safe : bad (prefixLaw (after B.q (keep T)) B.requests m) B.event < 1) :
    SingleStage rev Z Y S m h H := {B with q := after B.q (keep T), positive := safe}

theorem fixedVisibleStage_original
    (hp : 0 < prob B.q (keep T))
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests m) B.event < 1) :
    (fixedVisibleStage B T safe).original = after B.original (keep (fun x => T (B.raw x))) := by
  have H : bad (after (prefixLaw B.q B.requests m) (keep (fun x => T x.1))) B.event < 1 := by
    rwa [original_prefix_condition] at safe
  have hp' : 0 < prob (prefixLaw B.q B.requests m) (keep (fun x => T x.1)) := by
    rw [prefix_joint]
    unfold prob
    rw [SATGraph.avg_joint]
    have ht : (fun z : Z => avg (iid B.requests (Fin m)) (fun _ => (keep T).bit z)) =
      (keep T).bit := funext fun z => avg_const _ _
    exact (congrArg (avg B.q) ht).symm ▸ hp
  change stacked (select (prefixLaw (after B.q (keep T)) B.requests m) B.event safe)
      (fun z => Probe.uniform (B.Injection z)) =
    after (stacked (select (prefixLaw B.q B.requests m) B.event B.positive)
      (fun z => Probe.uniform (B.Injection z))) (keep (fun x => T x.1.val.1))
  rw [stacked_after_left (select _ _ B.positive)
    (fun z => Probe.uniform (B.Injection z)) (fun z : B.Prefix => T z.val.1)]
  have sel := after_select_order (prefixLaw B.q B.requests m) (fun x => T x.1) B.event hp' B.positive H
  apply congrArg (fun p => stacked p (fun z => Probe.uniform (B.Injection z)))
  rw [sel]
  congr 1
  exact original_prefix_condition B.q B.requests T

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.original_prefix_condition
#print axioms Response.ERLower.ReportFixed.typed_prefix_guard_loss
#print axioms Response.ERLower.ReportFixed.fixedVisibleStage_original
