module

public import CriticalQuerySupercriticalOneRoundFilter
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

/-! Exact finite-time warning messages for parallel core peeling.
No infinite-time core regularity is assumed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

def nativePeelNeighbours (u : V) : Finset V := univ.filter (G.Adj u)

def nativePeelWarning : ℕ→V→V→Bool
  | 0, _, _ => true
  | t+1,u,v => decide (d-1≤
      (((nativePeelNeighbours G u).erase v).filter (fun w=>nativePeelWarning t w u=true)).card)

def nativeWarningSurvivors : ℕ→Finset V
  | 0 => univ
  | t+1 => univ.filter (fun u=>d≤((nativePeelNeighbours G u).filter
      (fun v=>nativePeelWarning G d t v u=true)).card)

def nativeParallelPeel : ℕ→Finset V
  | 0 => univ
  | t+1 => (nativeParallelPeel t).filter (fun u=>d≤
      ((nativePeelNeighbours G u).filter (fun v=>v∈nativeParallelPeel t)).card)

theorem native_peel_warning_decreasing (t : ℕ) (u v : V) :
    nativePeelWarning G d (t+1) u v=true → nativePeelWarning G d t u v=true := by
  induction t generalizing u v with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    change decide (d-1≤(((nativePeelNeighbours G u).erase v).filter
      (fun w=>nativePeelWarning G d (t+1) w u=true)).card)=true at h
    change decide (d-1≤(((nativePeelNeighbours G u).erase v).filter
      (fun w=>nativePeelWarning G d t w u=true)).card)=true
    refine decide_eq_true ((of_decide_eq_true h).trans (card_le_card ?_))
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,ih w u (mem_filter.mp hw).2⟩

theorem native_warning_survivors_decreasing (t : ℕ) :
    nativeWarningSurvivors G d (t+1)⊆nativeWarningSurvivors G d t := by
  cases t with
  | zero => exact subset_univ _
  | succ t =>
    intro u hu
    simp only [nativeWarningSurvivors,mem_filter,mem_univ,true_and] at hu ⊢
    exact hu.trans (card_le_card (fun v hv=>mem_filter.mpr ⟨(mem_filter.mp hv).1,
      native_peel_warning_decreasing G d t v u (mem_filter.mp hv).2⟩))

theorem native_warning_surviving_vertex_sends (t : ℕ) (u v : V)
    (h : u∈nativeWarningSurvivors G d t) : nativePeelWarning G d t u v=true := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [nativePeelWarning,decide_eq_true_eq]
    simp only [nativeWarningSurvivors,mem_filter,mem_univ,true_and] at h
    have he :
        (((nativePeelNeighbours G u).erase v).filter (fun w=>nativePeelWarning G d t w u=true))=
        (((nativePeelNeighbours G u).filter (fun w=>nativePeelWarning G d t w u=true)).erase v) := by
      ext w
      simp [and_assoc,and_left_comm]
    rw [he]
    have hC := pred_card_le_card_erase (s:=(nativePeelNeighbours G u).filter
       (fun w=>nativePeelWarning G d t w u=true)) (a:=v)
    omega

theorem native_warning_neighbor_matches_survivor (t : ℕ) (u v : V)
    (hu : u∈nativeWarningSurvivors G d t) (huv : G.Adj u v) :
    nativePeelWarning G d t v u=true ↔ v∈nativeWarningSurvivors G d t := by
  refine ⟨fun h=>?_,fun h=>native_warning_surviving_vertex_sends G d t v u h⟩
  cases t with
  | zero => exact mem_univ _
  | succ t =>
    have hReverse := native_peel_warning_decreasing G d t u v
      (native_warning_surviving_vertex_sends G d (t+1) u v hu)
    let F := (nativePeelNeighbours G v).filter (fun w=>nativePeelWarning G d t w v=true)
    have hm : u∈F := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,huv.symm⟩,hReverse⟩
    simp only [nativePeelWarning,decide_eq_true_eq] at h
    have he : (((nativePeelNeighbours G v).erase u).filter (fun w=>nativePeelWarning G d t w v=true))=F.erase u := by
      ext w
      simp [F,and_assoc,and_left_comm]
    rw [he] at h
    have hc := card_erase_add_one hm
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change d≤F.card
    omega

theorem native_warning_survivors_eq_parallel_peeling (t : ℕ) :
    nativeWarningSurvivors G d t=nativeParallelPeel G d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [nativeParallelPeel,←ih]
    ext u
    have hLocal (hu : u∈nativeWarningSurvivors G d t) :
        ((nativePeelNeighbours G u).filter
          (fun v=>nativePeelWarning G d t v u=true))=
        ((nativePeelNeighbours G u).filter (fun v=>v∈nativeWarningSurvivors G d t)) := by
      apply filter_congr
      intro v hv
      exact native_warning_neighbor_matches_survivor G d t u v hu (mem_filter.mp hv).2
    constructor
    · intro h
      have hu := native_warning_survivors_decreasing G d t h
      have hh := (mem_filter.mp h).2
      rw [hLocal hu] at hh
      exact mem_filter.mpr ⟨hu,hh⟩
    · intro h
      obtain ⟨hu,hh⟩ := mem_filter.mp h
      rw [←hLocal hu] at hh
      exact mem_filter.mpr ⟨mem_univ _,hh⟩

#print axioms native_warning_survivors_eq_parallel_peeling
end
end JSP960.CriticalQuery.FixedSample

