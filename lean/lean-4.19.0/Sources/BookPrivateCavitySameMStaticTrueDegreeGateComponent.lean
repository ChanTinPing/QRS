module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordRank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_setscan_inactive_mask (p m : Offer→Bool) (A : List Offer) (G : Finset Edge)
    (h : ∀ t∈A,m t=true → p t=false → ¬t.edges.toFinset⊆G) :
    degreeGateSetScan m A G=degreeGateSetScan (fun t=>p t && m t) A G := by
  induction A generalizing G with
  | nil => rfl
  | cons t A ih =>
    have hS : degreeGateSetStep m G t=degreeGateSetStep (fun u=>p u && m u) G t := by
      cases hp : p t
      · cases hm : m t
        · simp [degreeGateSetStep,hp,hm]
        · simp [degreeGateSetStep,hp,hm,h t (by simp) hm hp]
      · simp [degreeGateSetStep,hp]
    change degreeGateSetScan m A (degreeGateSetStep m G t)=
      degreeGateSetScan (fun u=>p u && m u) A (degreeGateSetStep (fun u=>p u && m u) G t)
    rw [←hS]
    apply ih
    intro u hu hm hp hb
    exact h u (by simp [hu]) hm hp (hb.trans (degree_gate_setstep_subset _ _ _))

theorem degree_gate_setscan_disjoint_mask (p : Offer→Bool) (A : List Offer) (G H V : Finset Edge)
    (hG : ∀ e∈V,e∈G↔e∈H)
    (hA : ∀ t∈A, if p t then t.edges.toFinset⊆V else Disjoint t.edges.toFinset V) :
    ∀ e∈V,e∈degreeGateSetScan (fun _=>true) A G ↔ e∈degreeGateSetScan p A H := by
  induction A generalizing G H with
  | nil => exact hG
  | cons t A ih =>
    have ht := hA t (by simp)
    have hStep (e : Edge) (he : e∈V) :
        e∈degreeGateSetStep (fun _=>true) G t ↔ e∈degreeGateSetStep p H t := by
      cases h : p t
      · have ht' : Disjoint t.edges.toFinset V := by simpa [h] using ht
        have hn : e∉t.edges.toFinset := fun hh=>disjoint_left.mp ht' hh he
        unfold degreeGateSetStep
        simp only [h,Bool.false_eq_true,false_and,ite_false,true_and]
        split <;> simp [mem_sdiff,hn,hG e he]
      · have ht' : t.edges.toFinset⊆V := by simpa [h] using ht
        have hG' := degree_gate_setstep_support p t V G H hG (fun _=>ht') e he
        simpa only [degreeGateSetStep,h] using hG'
    exact ih _ _ hStep (fun u hu=>hA u (by simp [hu]))

theorem degree_gate_rank_mass_inactive (R : Finset Offer) (G : Finset Edge) (e : Edge)
    (p : Offer→Bool)
    (h : ∀ t∈R,p t=false → ¬t.edges.toFinset⊆G) :
    degreeGateRankMass R G e (fun _=>true)=degreeGateRankMass (R.filter fun t=>p t=true) G e (fun _=>true) := by
  have hM : degreeGateRankMass R G e (fun _=>true) =
      degreeGateRankMass R G e (fun t=>p t && true) := by
    unfold degreeGateRankMass
    dsimp only
    congr 1
    funext a
    unfold degreeGateRankProbe
    rw [degree_gate_setscan_inactive_mask p (fun _=>true) _ G (fun t ht _ hp=>?_)]
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h _ (a i).2 hp
  have hFilter : (R.toList.filter p).toFinset=R.filter fun t=>p t=true := by
    ext t
    simp
  rw [hM,←hFilter,←degree_gate_rank_mass_filter R.toList (nodup_toList _) p (fun _=>true),toList_toFinset]

theorem degree_gate_rank_mass_disjoint (R : Finset Offer) (G V : Finset Edge) (e : Edge) (he : e∈V)
    (p : Offer→Bool) (hV : V⊆G)
    (h : ∀ t∈R,if p t then t.edges.toFinset⊆V else Disjoint t.edges.toFinset V) :
    degreeGateRankMass R G e (fun _=>true)=degreeGateRankMass (R.filter fun t=>p t=true) V e (fun _=>true) := by
  have hM : degreeGateRankMass R G e (fun _=>true)=degreeGateRankMass R V e p := by
    unfold degreeGateRankMass
    dsimp only
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [degreeGateRankProbe,decide_eq_true_eq]
    apply degree_gate_setscan_disjoint_mask p _ G V V (fun x hx=>⟨fun _=>hx,fun _=>hV hx⟩) ?_ e he
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h _ (a i).2
  have hFilter : (R.toList.filter p).toFinset=R.filter fun t=>p t=true := by
    ext t
    simp
  rw [hM,←hFilter,←degree_gate_rank_mass_filter R.toList (nodup_toList _) p (fun _=>true),toList_toFinset]
  simp
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
