module

public import Response.SumFree.Core.Trajectories
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {V : ℝ}

theorem reverse_intersection (h : RepCap s B) (hx : x ≠ -x)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ((minusRow s x ∩ danger s {-x}).card:ℝ) ≤ V + 2*((B:ℝ)+2)+4 := by
  let U := plusRow s x ∩ minusRow s x
  let F := plusRow s (-x) ∩ minusRow s x
  let G := minusRow s x ∩ minusRow s (-x)
  have he : minusRow s x ∩ danger s {-x} ⊆ U ∪ (F ∪ G) ∪ extras s (-x) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    have ht := danger_arith s (-x) hb
    simp only [arith,band,neg_neg,mem_union] at ht
    simp only [U,F,G,mem_union,mem_inter]
    tauto
  have hh : (minusRow s x ∩ danger s {-x}).card ≤ U.card + ((B+2)+(B+2)) + 4 :=
    (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add (h.pm hx.symm) (h.mm hx))) _))
        (extras_card _ _)))
  have hh' : ((minusRow s x ∩ danger s {-x}).card:ℝ) ≤
      (U.card:ℝ)+(((B:ℝ)+2)+(B+2))+4 := by exact_mod_cast hh
  change (U.card:ℝ) ≤ V at hv
  linarith

namespace Row
variable (R : Row N)

theorem reflection_only (h : R.kind = .reflection) {p : ZMod N × ZMod N}
    (hp : p ∈ R.edges) : p.1+p.2 = R.root := by
  unfold edges at hp
  rw [h] at hp
  exact (mem_filter.mp hp).2

theorem crossing_loss (h : RepCap s B) (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (ha : R.active (insert y s)) :
    ∃ T : Finset (ZMod N), (T.card:ℝ) ≤ V + 16*((B:ℝ)+2)+8 ∧
      ∀ p ∈ crosses R.edges s, p.2 ∉ available (insert y s) → p.2 ∈ T := by
  have hn : R.root ≠ y := fun e => ha.1 (mem_insert.mpr (.inl e))
  by_cases ho : -R.root = y
  · subst y
    have hk : R.kind = .reflection := ha.2.resolve_right (fun hh => hh (mem_insert_self _ _))
    have hne : R.root ≠ -R.root := fun he => by
      have := R.typeAt.mpr he
      rw [hk] at this
      contradiction
    refine ⟨minusRow s R.root ∩ danger s {-R.root},?_,?_⟩
    · linarith [reverse_intersection h hne hv,Nat.cast_nonneg (α := ℝ) B]
    intro p hp he
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hp
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨h₂,?_⟩,lost h₂ hy he⟩
    rw [← R.reflection_only hk hl,add_sub_cancel_right]
    exact h₁
  refine ⟨danger s {R.root} ∩ danger s {y},?_,?_⟩
  · apply le_trans (b := 16*((B:ℝ)+2)+8)
    · exact_mod_cast h.danger_inter hn ho
    linarith [show 0 ≤ V from le_trans (by positivity) hv]
  intro p hp he
  exact mem_inter.mpr ⟨cross_danger (R.cross_sub s hp),lost (mem_filter.mp hp).2.2 hy he⟩

theorem row_up (s : Finset (ZMod N)) (y : ZMod N) :
    R.D (insert y s) ≤ R.D s + 3 := by
  have h : crosses R.edges (insert y s) ⊆ crosses R.edges s ∪
      ((link R.root).filter (fun p => p.1 = y)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    rcases mem_insert.mp ha with ha|ha
    · exact mem_union_right _ (mem_filter.mpr ⟨R.subset hl,ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,ha,available_anti (subset_insert _ _) hb⟩)
  rw [R.D_count,R.D_count]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (link_fiber R.root y) _))

theorem row_change (h : RepCap s B) (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (ha : R.active (insert y s)) :
    |R.D (insert y s) - R.D s| ≤ 3*V + fall B := by
  obtain ⟨T,hT,hh⟩ := R.crossing_loss h hv hy ha
  have hs : crosses R.edges s ⊆ crosses R.edges (insert y s) ∪
      ((link R.root).filter (fun p => p.2 ∈ T)) := by
    intro p hp
    obtain ⟨hl,h₁,_⟩ := mem_filter.mp hp
    by_cases h₂ : p.2 ∈ available (insert y s)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,mem_insert_of_mem h₁,h₂⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨R.subset hl,hh _ hp h₂⟩)
  have he : R.D s ≤ R.D (insert y s) + 3*(T.card:ℝ) := by
    rw [R.D_count,R.D_count]
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (fiber_loss R.root T Prod.snd (link_snd R.root)) _))
  unfold fall
  have hn := (show 0 ≤ V from le_trans (by positivity) hv)
  exact abs_le.mpr ⟨by linarith,by linarith [R.row_up s y,Nat.cast_nonneg (α := ℝ) B]⟩

end Row
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} (R : Row N)

def rejected (s : Finset (ZMod N)) := (R.pairs s).filter (fun p => Conflict s p.1 p.2)

theorem missed_cover (ha : R.active s) :
    R.rejected s ⊆ ((link R.root).filter (fun p => p.1 ∈ witnessMask R.root s)) ∪
      (doubles R.root s ∪ (doubles R.root s).image Prod.swap) := by
  let x := R.root
  have hn : x ∉ s := ha.1
  rintro ⟨y,z⟩ hp
  obtain ⟨hi,hc⟩ := mem_filter.mp hp
  have hR := (mem_filter.mp hi).1
  have hi := R.pairs_sub s hi
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
  change y+z=x ∨ y+x=z ∨ z+x=y at hh
  change Conflict s y z at hc
  by_cases hd : y+y=z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hd⟩))
  by_cases hr : z+z=y
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(z,y),mem_filter.mpr ⟨reverse_inside hi,hr⟩,rfl⟩))
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hl,mem_filter.mpr ⟨hy,?_⟩⟩
  change y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s
  have hdich : y+z=x ∨ -x ∉ s ∧ (y+x=z ∨ z+x=y) := by
    rcases ha.2 with hk|ho
    · exact .inl (R.reflection_only hk hR)
    exact hh.imp_right (fun he => ⟨ho,he⟩)
  rcases hdich with hh|⟨ho,hh|hh⟩
  · rcases hc with h|h|h|h|h
    · exact False.elim (hn (hh ▸ h))
    · right;left;rw [← hh,show y+y-(y+z)=y-z by abel];exact h
    · right;right;rw [← hh,show y+z-(y+y)=z-y by abel];exact h
    · exact False.elim (hd h)
    exact False.elim (hr h)
  · subst z
    rcases hc with h|h|h|h|h
    · left;rw [add_assoc];exact h
    · exact False.elim (ho (by rw [show -x=y-(y+x) by abel];exact h))
    · exact False.elim (hn (by simpa using h))
    · exact False.elim (hd h)
    exact False.elim (hr h)
  subst y
  rcases hc with h|h|h|h|h
  · right;left;rw [show z+x+(z+x)-x=z+x+z by abel];exact h
  · exact False.elim (hn (by simpa using h))
  · exact False.elim (ho (by rw [show -x=z-(z+x) by abel];exact h))
  · exact False.elim (hd h)
  exact False.elim (hr h)

theorem missed_count (ha : R.active s) :
    (R.rejected s).card ≤ 3*(witnessMask R.root s).card + 8 := by
  apply (card_le_card (R.missed_cover ha)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (fiber_loss R.root _ Prod.fst (link_fiber R.root))
  exact (card_union_le _ _).trans (Nat.add_le_add (doubles_count _ _)
    (card_image_le.trans (doubles_count _ _)))

theorem birth_sum (s : Finset (ZMod N)) :
    ∑ p ∈ R.edges, birth p.1 p.2 s = R.H s - (R.rejected s).card := by
  let U := R.pairs s
  let P := fun p : ZMod N × ZMod N => Conflict s p.1 p.2
  have he : ∀ p ∈ R.edges, birth p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p then 1 else 0 := by
    intro p hp
    have hne := (mem_filter.mp (R.subset hp)).2.1.symm
    simp [birth,indicator,hne,P]
  rw [sum_congr rfl he,sum_boole,R.H_count]
  have hf : R.edges.filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p) =
      U.filter (fun p => ¬P p) := by
    ext p
    simp [U,pairs,and_assoc]
  rw [hf,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s := U) P)

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ : ℝ} (R : Row N)

theorem pair_jump_up (s : Finset (ZMod N)) (y : ZMod N) : R.H (insert y s) ≤ R.H s := by
  rw [R.H_count,R.H_count]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hl,available_anti (subset_insert _ _) ha,available_anti (subset_insert _ _) hb⟩

theorem pair_fall (hd : DegreeCap δ s) (hy : y ∈ available s) :
    |R.H (insert y s) - R.H s| ≤ 6*δ*(available s).card := by
  let T := danger s {y}
  let f := fun g : ZMod N × ZMod N → ZMod N => (link R.root).filter (fun p => g p ∈ T)
  have hs : R.pairs s ⊆
      R.pairs (insert y s) ∪ (f Prod.fst ∪ f Prod.snd) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases ha' : p.1 ∈ available (insert y s)
    · by_cases hb' : p.2 ∈ available (insert y s)
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,ha',hb'⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨R.subset hl,lost hb hy hb'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨R.subset hl,lost ha hy ha'⟩))
  have he : R.H s ≤ R.H (insert y s) + 6*(T.card:ℝ) := by
    rw [R.H_count,R.H_count]
    have hc : (f Prod.fst ∪ f Prod.snd).card ≤ 6*T.card := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add (fiber_loss R.root T Prod.fst (link_fiber R.root))
        (fiber_loss R.root T Prod.snd (link_snd R.root))).trans (by omega)
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
  have hh : (T.card:ℝ) ≤ δ*(available s).card := by
    unfold T
    rw [danger_degree hy]
    push_cast
    exact hd.2 y hy
  rw [abs_of_nonpos (sub_nonpos.mpr (R.pair_jump_up s y))]
  linarith

theorem row_variation (hd : DegreeCap δ s) :
    step s (fun t => |R.D t - R.D s|) ≤
      R.H s / (available s).card + δ*R.D s := by
  unfold D H d2 twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ R.edges, |crossing p.1 p.2 t - crossing p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum R.edges (fun p t => |crossing p.1 p.2 t - crossing p.1 p.2 s|),
      sum_div,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun p _ => crossing_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem pair_variation (hd : DegreeCap δ s) :
    step s (fun t => |R.H t - R.H s|) ≤
      (2*δ)*R.H s := by
  unfold H twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ R.edges, |inside p.1 p.2 t - inside p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum R.edges (fun p t => |inside p.1 p.2 t - inside p.1 p.2 s|),mul_sum]
    exact sum_le_sum (fun p _ => inside_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ : ℝ} (R : Row N)

abbrev Coordinate (N : ℕ) := ℕ → Finset (ZMod N) → ℝ

def u : Coordinate N := fun j s =>
  R.weight*√(N:ℝ)*ratio R.D 1 s - 3*(j:ℝ)/√(N:ℝ)

def z : Coordinate N := fun _ s =>
  R.weight*((N:ℝ)/2)*ratio R.H 2 s - 3/2

def delta (X : Coordinate N) : Increment (ZMod N) := fun j s t => X (j+1) t - X j s

def stopped (X : Coordinate N) : Increment (ZMod N) :=
  fun j s t => if R.active t then delta X j s t else 0

def skip (X : Coordinate N) : Increment (ZMod N) :=
  fun j s t => R.stopped X j s t - delta X j s t

def firstPrice (s : Finset (ZMod N)) (δ A : ℝ) :=
  R.weight*√(N:ℝ)*(8*(A+R.D s*δ)/((available s).card:ℝ)^1) + 3/√(N:ℝ)

def secondPrice (s : Finset (ZMod N)) (δ A : ℝ) :=
  R.weight*((N:ℝ)/2)*(8*(A+R.H s*δ)/((available s).card:ℝ)^2)

theorem delta_u (j : ℕ) (s t : Finset (ZMod N)) :
    delta R.u j s t =
      R.weight*√(N:ℝ)*(ratio R.D 1 t-ratio R.D 1 s)-3/√(N:ℝ) := by
  unfold delta u
  push_cast
  ring

theorem delta_z (j : ℕ) (s t : Finset (ZMod N)) :
    delta R.z j s t = R.weight*((N:ℝ)/2)*(ratio R.H 2 t-ratio R.H 2 s) := by
  unfold delta z
  ring

theorem first_mono (s : Finset (ZMod N)) (δ : ℝ) : Monotone (R.firstPrice s δ) := by
  have := R.positive
  intro a b hab
  unfold firstPrice
  gcongr

theorem second_mono (s : Finset (ZMod N)) (δ : ℝ) : Monotone (R.secondPrice s δ) := by
  have := R.positive
  intro a b hab
  unfold secondPrice
  gcongr

theorem first_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) : |delta R.u j s (insert y s)| ≤ R.firstPrice s δ |R.D (insert y s)-R.D s| := by
  have := R.positive
  rw [R.delta_u]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ 3/√(N:ℝ))]
  have hh := quotient_jump R.D 1 (.inl rfl) hd hδ hy
  rw [abs_of_nonneg (R.D_pos s)] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl

theorem second_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) : |delta R.z j s (insert y s)| ≤ R.secondPrice s δ |R.H (insert y s)-R.H s| := by
  have := R.positive
  rw [R.delta_z,abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*((N:ℝ)/2))]
  have hh := quotient_jump R.H 2 (.inr rfl) hd hδ hy
  rw [abs_of_nonneg (R.H_pos s)] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

omit [NeZero N] in
theorem stopped_le (X : Coordinate N) (j : ℕ) (s t : Finset (ZMod N)) :
    |R.stopped X j s t| ≤ |delta X j s t| := by
  unfold stopped
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem first_variation (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (j : ℕ) :
    step s (fun t => |R.stopped R.u j s t|) ≤ R.firstPrice s δ
      (R.H s / (available s).card + δ*R.D s) := by
  let f := fun t => |R.D t - R.D s|
  have he : step s (fun t => R.firstPrice s δ (f t)) = R.firstPrice s δ (step s f) := by
    unfold firstPrice
    rw [step_add,step_const,step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (R.first_mono s δ (R.row_variation hd))
  rw [← he]
  exact step_mono hd.1 (fun y hy => (R.stopped_le _ _ _ _).trans (R.first_raw hd hδ hy j))

theorem second_variation (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (j : ℕ) :
    step s (fun t => |R.stopped R.z j s t|) ≤ R.secondPrice s δ ((2*δ)*R.H s) := by
  let f := fun t => |R.H t - R.H s|
  have he : step s (fun t => R.secondPrice s δ (f t)) = R.secondPrice s δ (step s f) := by
    unfold secondPrice
    rw [step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (R.second_mono s δ (R.pair_variation hd))
  rw [← he]
  exact step_mono hd.1 (fun y hy => (R.stopped_le _ _ _ _).trans (R.second_raw hd hδ hy j))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {y : ZMod N} {δ V : ℝ} {B : ℕ}
  (R : Row N)

theorem first_jump (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (h : RepCap s B)
    (hv : ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V)
    (hy : y ∈ available s) (j : ℕ) :
    |R.stopped R.u j s (insert y s)| ≤ R.firstPrice s δ (3*V + fall B) := by
  by_cases ha : R.active (insert y s)
  · exact (R.stopped_le _ _ _ _).trans ((R.first_raw hd hδ hy j).trans
      (R.first_mono s δ (R.row_change h hv hy ha)))
  have hn := (mean_cap hd).1.trans (mean_cap hd).2
  have hx := R.D_pos s
  have ht := R.positive
  have hv' : 0 ≤ V := le_trans (by positivity) hv
  simp only [stopped,ha,ite_false,abs_zero]
  unfold firstPrice fall
  positivity

theorem second_jump (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s) (j : ℕ) :
    |R.stopped R.z j s (insert y s)| ≤ R.secondPrice s δ (6*δ*(available s).card) :=
  (R.stopped_le _ _ _ _).trans ((R.second_raw hd hδ hy j).trans
    (R.second_mono s δ (R.pair_fall hd hy)))

theorem skip_bound (X : Coordinate N) (j : ℕ) (ha : R.active s) (hq : available s ≠ ∅)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ y ∈ available s, |delta X j s (insert y s)| ≤ C) :
    |step s (R.skip X j s)| ≤ 2*C/(available s).card := by
  let x := R.root
  let F := fun y : ZMod N => if y ∈ ({x,-x} : Finset (ZMod N)) then C else 0
  have he : ∀ y ∈ available s, |R.skip X j s (insert y s)| ≤ F y := by
    intro y hy
    by_cases ht : R.active (insert y s)
    · simp only [skip,stopped,ht,ite_true,sub_self,abs_zero]
      unfold F
      split <;> positivity
    have hm : y ∈ ({x,-x} : Finset (ZMod N)) := by
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      apply ht
      refine ⟨fun h => (mem_insert.mp h).elim (Ne.symm hn.1) ha.1,?_⟩
      exact ha.2.imp_right (fun h hn' => (mem_insert.mp hn').elim (Ne.symm hn.2) h)
    simp only [skip,stopped,ht,ite_false,zero_sub,abs_neg,F,hm,ite_true]
    exact h _ hy
  apply (abs_average _ _).trans
  simp only [step,hq,ite_false]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum he).trans
  unfold F
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((available s).filter (fun y => y ∈ ({x,-x} : Finset (ZMod N)))).card ≤ 2 := by
    apply (card_le_card (show _ ⊆ ({x,-x} : Finset (ZMod N)) from
      fun _ hy => (mem_filter.mp hy).2)).trans
    simpa using card_insert_le x ({-x} : Finset (ZMod N))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc

theorem first_skip (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (ha : R.active s) (j : ℕ) :
    |step s (R.skip R.u j s)| ≤ 2*R.firstPrice s δ (R.D s + 3)/(available s).card := by
  have ht := R.positive
  have hn := R.D_pos s
  have hδ' := (mean_cap hd).1.trans (mean_cap hd).2
  apply R.skip_bound _ _ ha hd.1 (by unfold firstPrice;positivity)
  intro y hy
  apply (R.first_raw hd hδ hy j).trans
  apply R.first_mono
  exact abs_le.mpr ⟨by linarith [R.D_pos (insert y s)],by linarith [R.row_up s y]⟩

theorem second_skip (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (ha : R.active s) (j : ℕ) :
    |step s (R.skip R.z j s)| ≤ 2*R.secondPrice s δ (R.H s)/(available s).card := by
  have ht := R.positive
  have hn := R.H_pos s
  have hδ' := (mean_cap hd).1.trans (mean_cap hd).2
  apply R.skip_bound _ _ ha hd.1 (by unfold secondPrice;positivity)
  intro y hy
  apply (R.second_raw hd hδ hy j).trans
  apply R.second_mono
  exact abs_le.mpr ⟨by linarith [R.H_pos (insert y s)],by linarith [R.pair_jump_up s y]⟩

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] (R : Row N)

def centeredOpen (s : Finset (ZMod N)) (j : ℕ) :=
  freeze (ordinarySet s) (lpCenter (ordinarySet s) (uRow j s))

def firstLead (s : Finset (ZMod N)) (j : ℕ) :=
  2/√(N:ℝ)*R.z j s -
    R.weight*(∑ p ∈ crosses R.edges s, centeredOpen s j p.2)/(available s).card

def secondLead (s : Finset (ZMod N)) (j : ℕ) :=
  -(R.weight*√(N:ℝ)*(∑ p ∈ R.pairs s, centeredOpen s j p.2)/((available s).card:ℝ)^2)

def common (s : Finset (ZMod N)) :=
  ∑ p ∈ R.pairs s, ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card

theorem swap_sum (s : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ R.pairs s, f p.1 = ∑ p ∈ R.pairs s, f p.2 := by
  have hs : ∀ p ∈ R.pairs s, p.swap ∈ R.pairs s := by
    intro p hp
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨R.symmetric hl,h₂,h₁⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hs hs
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)

theorem hazard_pair_sum (s : Finset (ZMod N)) :
    ∑ p ∈ R.pairs s, (2*meanHazard s - hazard s {p.1,p.2}) =
      2*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) + R.common s := by
  have he : ∀ p : ZMod N × ZMod N, 2*meanHazard s - hazard s {p.1,p.2} =
      (meanHazard s - hazard s {p.1}) + (meanHazard s - hazard s {p.2}) +
      ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card := by
    intro p
    rw [pair_hazard]
    ring
  simp only [he,sum_add_distrib]
  rw [R.swap_sum s (fun v => meanHazard s - hazard s {v}),two_mul,common]

theorem skip_step (X : Coordinate N) (j : ℕ) (s : Finset (ZMod N)) :
    step s (R.stopped X j s) = step s (delta X j s) + step s (R.skip X j s) := by
  unfold skip
  rw [step_sub]
  ring

theorem raw_u (j : ℕ) (s : Finset (ZMod N)) :
    step s (delta R.u j s) =
      R.weight*√(N:ℝ)*(step s (ratio R.D 1) - ratio R.D 1 s) - 3/√(N:ℝ) := by
  rw [funext (R.delta_u j s),step_sub,step_const,step_scale,step_sub,step_const]

theorem raw_z (j : ℕ) (s : Finset (ZMod N)) :
    step s (delta R.z j s) =
      R.weight*((N:ℝ)/2)*(step s (ratio R.H 2) - ratio R.H 2 s) := by
  rw [funext (R.delta_z j s),step_scale,step_sub,step_const]

theorem u_drift (j : ℕ) {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (R.stopped R.u j s) - R.firstLead s j =
      R.weight*√(N:ℝ)*(step s (quotientError R.D 1 s) -
        (R.rejected s).card / ((available s).card:ℝ)^2) +
      R.weight*(∑ p ∈ crosses R.edges s, defect s j p.2) / (available s).card +
      step s (R.skip R.u j s) := by
  have hd : ∑ p ∈ crosses R.edges s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ crosses R.edges s, (meanHazard s - hazard s {p.2})) +
        ∑ p ∈ crosses R.edges s, centeredOpen s j p.2 := by
    simp only [defect,sum_add_distrib,← mul_sum,centeredOpen]
  have hc : ∑ p ∈ R.edges, crossing p.1 p.2 s * (meanHazard s - hazard s {p.2}) =
      ∑ p ∈ crosses R.edges s, (meanHazard s - hazard s {p.2}) := by
    simp only [crossing,indicator,ite_mul,one_mul,zero_mul,← sum_filter,crosses]
  rw [R.skip_step,R.raw_u]
  unfold D
  rw [ratio_d2 _ hq,R.birth_sum,hc,hd,firstLead,z]
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hz : (N:ℝ)/√(N:ℝ) = √(N:ℝ) := by
    rw [div_eq_iff (by positivity),← sq,sq_sqrt hn.le]
  unfold ratio
  linear_combination (-R.weight*R.H s / ((available s).card:ℝ)^2) * hz

theorem z_drift (j : ℕ) {s : Finset (ZMod N)} (hq : available s ≠ ∅) :
    step s (R.stopped R.z j s) - R.secondLead s j =
      R.weight*((N:ℝ)/2)*(step s (quotientError R.H 2 s) +
        R.common s / ((available s).card:ℝ)^2) +
      R.weight*√(N:ℝ)*(∑ p ∈ R.pairs s, defect s j p.2) / ((available s).card:ℝ)^2 +
      step s (R.skip R.z j s) := by
  have hd : ∑ p ∈ R.pairs s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) +
        ∑ p ∈ R.pairs s, centeredOpen s j p.2 := by
    simp only [defect,sum_add_distrib,← mul_sum,centeredOpen]
  have hc : ∑ p ∈ R.edges, inside p.1 p.2 s * (2*meanHazard s - hazard s {p.1,p.2}) =
      ∑ p ∈ R.pairs s, (2*meanHazard s - hazard s {p.1,p.2}) := by
    simp only [inside,indicator,ite_mul,one_mul,zero_mul,← sum_filter,pairs]
  rw [R.skip_step,R.raw_z]
  unfold H
  rw [ratio_d3 _ hq,hc,R.hazard_pair_sum,hd,secondLead]
  have he := sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  linear_combination
    (-R.weight*(∑ p ∈ R.pairs s, (meanHazard s - hazard s {p.2})) /
      ((available s).card:ℝ)^2) * he

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ} (R : Row N)

theorem cross_arithmetic {p : ZMod N × ZMod N} (h : p ∈ crosses R.edges s) :
    p.2 ∈ arith s R.root := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp (R.cross_sub s h)
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  apply mem_arith.mpr
  refine ⟨hb,?_⟩
  rcases hc with hc|hc|hc
  · right;left;rw [← hc,add_sub_cancel_right];exact ha
  · right;right;rw [← hc,add_sub_cancel_right];exact ha
  left;rw [add_comm,hc];exact ha

theorem crossing_exceptions (h : RepCap s B) :
    (((crosses R.edges s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      3*(3*((B:ℝ)+2)+2) := by
  let T := (arith s R.root).filter (fun y => -y ∈ s) ∪ fixed N
  have ht : T.card ≤ 3*(B+2)+2 :=
    (card_union_le _ _).trans (Nat.add_le_add (h.opposite_endpoints R.nonzero) (fixed_card N))
  have he : (crosses R.edges s).filter (fun p => p.2 ∉ ordinarySet s) ⊆
      (link R.root).filter (fun p => p.2 ∈ T) := by
    intro p hp
    obtain ⟨ha,hn⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨R.subset hl,?_⟩
    by_cases hh : p.2 = -p.2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨R.cross_arithmetic ha,by
      by_contra ho
      exact hn (mem_filter.mpr ⟨hb,hh,ho⟩)⟩)
  exact_mod_cast (card_le_card he).trans
    ((fiber_loss R.root T Prod.snd (link_snd R.root)).trans (Nat.mul_le_mul_left 3 ht))

theorem inner_exceptions (s : Finset (ZMod N)) :
    (((R.pairs s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      (oppositePairs R.root s).card + (6:ℝ) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (R.pairs_sub s)))).trans
    (Paths.inner_exceptions R.root s)

theorem common_bound (h : RepCap s B) (hd : DegreeCap δ s) :
    |R.common s| ≤ R.H s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ := by
  let T := R.pairs s
  let A := (16*((B:ℝ)+2)+8)/((available s).card:ℝ)
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have hh : ∀ p ∈ T,
      |((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card| ≤
        A + if -p.1 = p.2 then δ else 0 := by
    intro p hp
    rw [abs_of_nonneg (by positivity)]
    split
    · apply le_add_of_nonneg_of_le (by unfold A;positivity)
      have he := (hazard_cap hd (mem_filter.mp hp).2.1).2
      apply le_trans _ he
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)
    next hn =>
      rw [add_zero]
      obtain ⟨hl,_⟩ := mem_filter.mp (R.pairs_sub s hp)
      have hne := (mem_filter.mp hl).2.1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h.danger_inter hne hn
  have hc : (T.filter (fun p => -p.1=p.2)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (R.pairs_sub s))).trans
      (reverse_count R.nonzero (available s))
  unfold common
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,R.H_count]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ)

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ} (R : Row N)

def uPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  R.weight*√(N:ℝ)*(taylorPrice R.D 1 s δ (R.H s/(available s).card + δ*R.D s) +
      (R.rejected s).card/((available s).card:ℝ)^2) +
    R.weight*(R.D s * ordinaryPrice s B V δ + (3*(3*((B:ℝ)+2)+2))*(√(N:ℝ)*δ)) /
      (available s).card + 2*R.firstPrice s δ (R.D s+3) / (available s).card

def zPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  R.weight*((N:ℝ)/2)*(taylorPrice R.H 2 s δ ((2*δ)*R.H s) +
    (R.H s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ)/((available s).card:ℝ)^2) +
    R.weight*√(N:ℝ)*(R.H s * ordinaryPrice s B V δ +
      ((oppositePairs R.root s).card+6)*(√(N:ℝ)*δ)) /
      ((available s).card:ℝ)^2 + 2*R.secondPrice s δ (R.H s) / (available s).card

theorem u_bound (H : Paths.LocalRows s B V δ) (ha : (ordinarySet s).Nonempty)
    (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.u j s) - R.firstLead s j| ≤ R.uPrice s B V δ := by
  have hw := R.positive
  have he := defect_total (crosses R.edges s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (H.price_pos ha) H.degree j
    (fun _ h => defect_bound H.rep H.degree H.overlap j h)
    (R.crossing_exceptions H.rep)
  rw [← R.D_count] at he
  have hp := R.first_skip H.degree H.half hr j
  have ht := taylor_bound _ 1 (.inl rfl) H.degree H.half (R.row_variation H.degree)
  rw [R.u_drift j H.degree.1]
  unfold uPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card),abs_mul,abs_of_nonneg hw.le]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hw.le) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans (add_le_add ht (abs_of_nonneg (by positivity)).le)

theorem z_bound (H : Paths.LocalRows s B V δ) (ha : (ordinarySet s).Nonempty)
    (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.z j s) - R.secondLead s j| ≤ R.zPrice s B V δ := by
  have hw := R.positive
  have he := defect_total (R.pairs s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (H.price_pos ha) H.degree j
    (fun _ h => defect_bound H.rep H.degree H.overlap j h)
    (R.inner_exceptions s)
  rw [← R.H_count] at he
  have hp := R.second_skip H.degree H.half hr j
  have ht := taylor_bound _ 2 (.inr rfl) H.degree H.half (R.pair_variation H.degree)
  have hc := R.common_bound H.rep H.degree
  rw [R.z_drift j H.degree.1]
  unfold zPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*((N:ℝ)/2)),abs_div,
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ))]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  exact add_le_add ht (div_le_div_of_nonneg_right hc (by positivity))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {v J e : ℝ}

omit [NeZero N] in
theorem row_injective : Function.Injective (fun R : Row N => (R.kind,R.root)) := by
  rintro ⟨k,x,hx,hk⟩ ⟨l,y,hy,hl⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

instance : Fintype (Row N) := Fintype.ofInjective _ row_injective

theorem row_card (N : ℕ) [NeZero N] : Fintype.card (Row N) ≤ 4*N := by
  have h := Fintype.card_le_of_injective (fun R : Row N => (R.kind,R.root)) row_injective
  rw [Fintype.card_prod,ZMod.card,show Fintype.card Kind = 4 by decide] at h
  exact h

structure Budget (s : Finset (ZMod N)) (J v e : ℝ) where
  B : ℕ
  V : ℝ
  δ : ℝ
  rows : Paths.LocalRows s B V δ
  nonempty : (ordinarySet s).Nonempty
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  overlap : ∀ R : Row N, R.active s →
    ((plusRow s R.root ∩ minusRow s R.root).card:ℝ) ≤ V
  first : ∀ R : Row N, R.active s →
    R.firstPrice s δ (3*V+fall B) ≤ J ∧
    J * R.firstPrice s δ (R.H s/(available s).card + δ*R.D s) ≤ v
  second : ∀ R : Row N, R.active s →
    R.secondPrice s δ (6*δ*(available s).card) ≤ J ∧
    J * R.secondPrice s δ ((2*δ)*R.H s) ≤ v
  prices : ∀ R : Row N, R.active s → R.uPrice s B V δ ≤ e ∧ R.zPrice s B V δ ≤ e

namespace Budget
variable (T : Budget s J v e)

include T in
theorem inactive (R : Row N) (hr : ¬R.active s) (j : ℕ) (X : Row.Coordinate N) :
    IncrementBounds s j J v (R.stopped X) := by
  have he : ∀ y ∈ available s, |R.stopped X j s (insert y s)| ≤ 0 := by
    intro y _
    have h : ¬R.active (insert y s) := fun h => hr (R.active_anti (subset_insert _ _) h)
    simp [Row.stopped,h]
  have hh := step_mono (f := fun t => |R.stopped X j s t|) (g := fun _ => 0) T.rows.degree.1 he
  rw [step_const] at hh
  exact ⟨fun y hy => (he y hy).trans T.jump,
    (mul_nonpos_of_nonneg_of_nonpos T.jump hh).trans T.variance⟩

include T in
theorem first_bound (R : Row N) (j : ℕ) :
    IncrementBounds s j J v (R.stopped R.u) := by
  by_cases hr : R.active s
  · obtain ⟨ha,hb⟩ := T.first R hr
    exact ⟨fun _ hy => (R.first_jump T.rows.degree T.rows.half T.rows.rep (T.overlap R hr) hy j).trans ha,
      (mul_le_mul_of_nonneg_left (R.first_variation T.rows.degree T.rows.half j) T.jump).trans hb⟩
  exact T.inactive R hr j _

include T in
theorem second_bound (R : Row N) (j : ℕ) :
    IncrementBounds s j J v (R.stopped R.z) := by
  by_cases hr : R.active s
  · obtain ⟨ha,hb⟩ := T.second R hr
    exact ⟨fun _ hy => (R.second_jump T.rows.degree T.rows.half hy j).trans ha,
      (mul_le_mul_of_nonneg_left (R.second_variation T.rows.degree T.rows.half j) T.jump).trans hb⟩
  exact T.inactive R hr j _

include T in
theorem local_errors (R : Row N) (hr : R.active s) (j : ℕ) :
    |step s (R.stopped R.u j s) - R.firstLead s j| ≤ e ∧
    |step s (R.stopped R.z j s) - R.secondLead s j| ≤ e :=
  ⟨(R.u_bound T.rows T.nonempty hr j).trans (T.prices R hr).1,
   (R.z_bound T.rows T.nonempty hr j).trans (T.prices R hr).2⟩

end Budget
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Row
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {j : ℕ} {a : ℝ} (R : Row N)

theorem centered_bound (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (y : ZMod N) :
    |centeredOpen s j y| ≤ 2*a := by
  unfold centeredOpen freeze
  split
  next hy => exact Mixing.center_sup ha _ h _ hy
  rw [abs_zero]
  positivity

def r (N j : ℕ) := (3*(j:ℝ)/√(N:ℝ)+1)/√(N:ℝ)

theorem first_scale (h : |R.u j s| ≤ 1) :
    R.weight*R.D s / (available s).card ≤ r N j := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold r
  rw [le_div_iff₀ (by positivity)]
  unfold u ratio at h
  rw [pow_one] at h
  apply le_trans (b := R.weight*√(N:ℝ)*(R.D s / (available s).card))
  · exact le_of_eq (by ring)
  linarith [(abs_le.mp h).2]

theorem second_scale (h : |R.z j s| ≤ 1) :
    R.weight*√(N:ℝ)*R.H s / ((available s).card:ℝ)^2 ≤ 5/√(N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [le_div_iff₀ (by positivity)]
  unfold z ratio at h
  apply le_trans (b := 2*(R.weight*((N:ℝ)/2)*(R.H s/((available s).card:ℝ)^2)))
  · exact le_of_eq (by
      linear_combination (R.weight * R.H s / ((available s).card:ℝ)^2) * sq_sqrt hn.le)
  linarith [(abs_le.mp h).2]

theorem first_abs (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (hx : |R.u j s| ≤ 1) :
    |R.firstLead s j| ≤ (2/√(N:ℝ))*|R.z j s| + r N j * (2*a) := by
  have hw := R.positive
  have ht := sum_le_sum (s := crosses R.edges s) (fun p _ => centered_bound ha hn h p.2)
  rw [sum_const,nsmul_eq_mul,← R.D_count] at ht
  unfold firstLead
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2/√(N:ℝ)),abs_div,abs_mul,abs_of_nonneg hw.le,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card)]
  apply add_le_add le_rfl
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans ht) hw.le) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (R.first_scale hx) (by positivity))

theorem second_abs (ha : (ordinarySet s).Nonempty) (hn : 0 ≤ a)
    (h : ∀ y ∈ ordinarySet s, |uRow j s y| ≤ a) (hx : |R.z j s| ≤ 1) :
    |R.secondLead s j| ≤ (5/√(N:ℝ)) * (2*a) := by
  have hw := R.positive
  have ht := sum_le_sum (s := R.pairs s) (fun p _ => centered_bound ha hn h p.2)
  rw [sum_const,nsmul_eq_mul,← R.H_count] at ht
  unfold secondLead
  rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ R.weight*√(N:ℝ)),
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans ht) (by positivity)) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (R.second_scale hx) (by positivity))

end Auxiliary.Row
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {n : ℕ} {V J b : ℝ}

def legalSize (i : ℕ) (s : Finset (ZMod N)) :=
  ∀ R : Row N, R.active s → |R.u i s| ≤ 1 ∧ |R.z i s| ≤ 1

structure Control (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (V J : ℝ) where
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  budget : ∀ i < n, ∀ s, G i s → Budget s (jump i) (variance i) (bias i)
  size : ∀ i < n, ∀ s, G i s → legalSize i s

def first (R : Row N) := R.stopped R.u
def second (R : Row N) := R.stopped R.z
def rowQuiet (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (b : ℝ)
    (w : Stream (ZMod N)) := quiet G univ first n 0 b w ∧ quiet G univ second n 0 b w

namespace Control
variable (T : Control G n V J)

include T in
theorem noise (R : Row N) : NoiseBudget G (first R) n 0 V J ∧ NoiseBudget G (second R) n 0 V J := by
  have hV : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  constructor
  · refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
    intro j _ hj s hs
    rw [zero_add] at hj
    let H := T.budget j hj s hs
    exact ⟨H.rows.degree.1,T.cap _ hj,H.first_bound R j⟩
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
  intro j _ hj s hs
  rw [zero_add] at hj
  let H := T.budget j hj s hs
  exact ⟨H.rows.degree.1,T.cap _ hj,H.second_bound R j⟩

include T in
theorem simultaneous (hb : 0 < b) :
    expect n ∅ (fun w => mark (¬rowQuiet G n b w)) ≤
      16*N*exp (-(b^2)/(4*V+2*b*(2*J))) := by
  have h₁ := noise_union univ (fun R _ => (T.noise R).1) n le_rfl ∅ hb
  have h₂ := noise_union univ (fun R _ => (T.noise R).2) n le_rfl ∅ hb
  have he : ∀ w, mark (¬rowQuiet G n b w) ≤ mark (¬quiet G univ first n 0 b w) +
      mark (¬quiet G univ second n 0 b w) := by
    intro w
    by_cases hfirst : quiet G univ first n 0 b w <;>
      by_cases hsecond : quiet G univ second n 0 b w <;>
      norm_num [rowQuiet, mark, hfirst, hsecond]
  apply (expect_mono n ∅ he).trans
  have hh := expect_linear n (∅ : Finset (ZMod N))
    (fun w => mark (¬quiet G univ first n 0 b w))
    (fun w => mark (¬quiet G univ second n 0 b w)) 1
  simp only [one_mul] at hh
  rw [hh]
  apply (add_le_add h₁ h₂).trans
  rw [card_univ]
  have hc : (Fintype.card (Row N):ℝ) ≤ 4*N := by exact_mod_cast row_card N
  linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-(b^2)/(4*V+2*b*(2*J)))).le]

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b : ℝ}

omit [NeZero N] in
theorem remain_active (hw : Monotone w) {R : Row N} (ha : R.active (w (o+j))) :
    ∀ l ≤ j, R.active (w (o+l)) :=
  fun _ h => R.active_anti (hw (Nat.add_le_add_left h _)) ha

omit [NeZero N] in
theorem restart_sum (hw : Monotone w) {R : Row N} (ha : R.active (w (o+j)))
    (X : Row.Coordinate N) :
    (∑ l ∈ range j, R.stopped X (o+l) (w (o+l)) (w (o+l+1))) =
      X (o+j) (w (o+j)) - X o (w o) := by
  let f := fun i => X (o+i) (w (o+i))
  have h : ∀ l ∈ range j, R.stopped X (o+l) (w (o+l)) (w (o+l+1)) = f (l+1) - f l := by
    intro l hl
    have ht : R.active (w (o+l+1)) := remain_active hw ha (l+1) (mem_range.mp hl)
    simp only [Row.stopped,ht,ite_true]
    exact rfl
  rw [sum_congr rfl h,sum_range_sub]
  rfl

theorem restart_lead (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j)))
    (X : Row N → Row.Coordinate N)
    (hq : quiet G univ (fun A : Row N => A.stopped (X A)) n 0 b w)
    (err L : ℕ → ℝ)
    (h : ∀ l < j,
      |step (w (o+l)) (R.stopped (X R) (o+l) (w (o+l))) - L l| ≤ err l) :
    |X R (o+j) (w (o+j))| ≤
      |X R o (w o)| + 2*b + (∑ l ∈ range j, err l) + ∑ l ∈ range j, |L l| := by
  have he := accumulated_error hq hj hg (fun A => X A o (w o)) (fun i _ => L i) err R (mem_univ _) h
  unfold accumulated at he
  rw [restart_sum hw ha,add_sub_cancel] at he
  have ht := (abs_add_le (X R (o+j) (w (o+j)) - ∑ l ∈ range j, L l)
      (∑ l ∈ range j, L l)).trans (add_le_add he (abs_sum_le_sum_abs _ _))
  rwa [sub_add_cancel] at ht

theorem Control.prefix (T : Control G n V J) (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j)))
    (hq : rowQuiet G n b w) :
    let E := 2*b + ∑ l ∈ range j, T.bias (o+l)
    |R.u (o+j) (w (o+j))| ≤ |R.u o (w o)| + E +
      ∑ l ∈ range j, |R.firstLead (w (o+l)) (o+l)| ∧
    |R.z (o+j) (w (o+j))| ≤ |R.z o (w o)| + E +
      ∑ l ∈ range j, |R.secondLead (w (o+l)) (o+l)| := by
  intro E
  have ht : ∀ l < j, G (o+l) (w (o+l)) := by
    intro l hl
    simpa using hg (o+l) (by omega)
  have he := fun l (hl : l < j) => (T.budget (o+l) (by omega) _ (ht l hl)).local_errors
    R (remain_active hw ha l hl.le) (o+l)
  unfold E
  simp only [← add_assoc]
  constructor
  · exact restart_lead hw hg hj ha Row.u hq.1 (fun l => T.bias (o+l))
      (fun l => R.firstLead (w (o+l)) (o+l)) (fun l h => (he l h).1)
  exact restart_lead hw hg hj ha Row.z hq.2 (fun l => T.bias (o+l))
    (fun l => R.secondLead (w (o+l)) (o+l)) (fun l h => (he l h).2)

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {i : ℕ}

def Row.cost (i : ℕ) (s : Finset (ZMod N)) (R : Row N) :=
  if R.active s then |R.u i s| + |R.z i s| else 0

def scores (i : ℕ) (s : Finset (ZMod N)) := insert 0 (univ.image (Row.cost i s))

def error (i : ℕ) (s : Finset (ZMod N)) :=
  (scores i s).sup' (insert_nonempty _ _) id

theorem error_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ R : Row N, R.active s → |R.u i s| + |R.z i s| ≤ C) : error i s ≤ C := by
  apply sup'_le
  intro x hx
  rcases mem_insert.mp hx with he|he
  · exact he.symm ▸ hc
  obtain ⟨R,_,rfl⟩ := mem_image.mp he
  simp only [id,Row.cost]
  split
  next hr => exact h _ hr
  exact hc

theorem error_nonneg (i : ℕ) (s : Finset (ZMod N)) : 0 ≤ error i s :=
  le_sup' id (mem_insert_self _ _)

theorem row_below (R : Row N) (hr : R.active s) (i : ℕ) :
    |R.u i s| + |R.z i s| ≤ error i s := by
  have h : Row.cost i s R ∈ scores i s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ R))
  have ht := le_sup' id h
  change Row.cost i s R ≤ error i s at ht
  simpa only [Row.cost,hr,ite_true] using ht

theorem ordinary_below {x : ZMod N} (hx : x ∈ ordinarySet s) (i : ℕ) :
    |uRow i s x| + |zRow i s x| ≤ error i s := by
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp hx
  let R : Row N := ⟨.ordinary,x,available_ne_zero ha,by simp [hn]⟩
  have hr : R.active s := ⟨(mem_available.mp ha).1,Or.inr ho⟩
  have hu : uRow i s x = R.u i s := by
    simp [R,Row.u,Row.weight,Row.D,Row.edges,ratio,uRow]
    ring
  have hz : zRow i s x = R.z i s := by
    simp [R,Row.z,Row.weight,Row.H,Row.edges,ratio,zRow]
    ring
  rw [hu,hz]
  exact row_below R hr i

def feedback (N i : ℕ) := 2*Row.r N i + 10/√(N:ℝ)
def amplification (N i : ℕ) := 2/√(N:ℝ) + feedback N i

theorem feedback_nonneg (N i : ℕ) : 0 ≤ feedback N i := by
  unfold feedback Row.r
  positivity

theorem amplification_nonneg (N i : ℕ) : 0 ≤ amplification N i :=
  add_nonneg (by positivity) (feedback_nonneg N i)

theorem combined_lead (R : Row N) (hr : R.active s) (ha : (ordinarySet s).Nonempty)
    (hs : legalSize i s) {a : ℝ} (hn : 0 ≤ a) (h : ∀ y ∈ ordinarySet s, |uRow i s y| ≤ a) :
    |R.firstLead s i| + |R.secondLead s i| ≤
      2/√(N:ℝ)*|R.z i s| + feedback N i*a := by
  obtain ⟨hu,hz⟩ := hs R hr
  apply (add_le_add (R.first_abs ha hn h hu) (R.second_abs ha hn h hz)).trans
  unfold feedback
  exact le_of_eq (by ring)

theorem absolute_lead (R : Row N) (hr : R.active s) (ha : (ordinarySet s).Nonempty)
    (hs : legalSize i s) :
    |R.firstLead s i| + |R.secondLead s i| ≤ amplification N i * error i s := by
  apply (combined_lead R hr ha hs (error_nonneg i s) (fun _ hy =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (ordinary_below hy i))).trans
  rw [amplification,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (row_below R hr i)) (by positivity)) le_rfl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b : ℝ}

omit [NeZero N] in
theorem prefix_active (hg : activeUntil G 0 (o+j) w) {l : ℕ} (hl : l ≤ j) :
    activeUntil G 0 (o+l) w := fun i h => hg i (by omega)

omit [NeZero N] in
theorem at_time (hg : activeUntil G 0 (o+j) w) (l : ℕ) (hl : l < j) :
    G (o+l) (w (o+l)) := by simpa using hg (o+l) (by omega)

namespace Control
variable (T : Control G n V J)

def allowance (b : ℝ) := 2*b + ∑ l ∈ range n, T.bias l

theorem allow_pos (hb : 0 ≤ b) : 0 ≤ T.allowance b :=
  add_nonneg (by positivity) (sum_nonneg (fun _ _ => T.error _))

theorem allow_mono (b : ℝ) (hj : o+j ≤ n) :
    2*b + ∑ l ∈ range j, T.bias (o+l) ≤ T.allowance b := by
  have h := sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun i _ _ => T.error i)
  rw [sum_range_add] at h
  apply add_le_add le_rfl
  exact (le_add_of_nonneg_left (sum_nonneg (s := range o) (fun i _ => T.error i))).trans h

theorem row_control (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) {R : Row N} (ha : R.active (w (o+j))) (hq : rowQuiet G n b w)
    (F : ℕ → ℝ)
    (hf : ∀ l < j, |R.firstLead (w (o+l)) (o+l)| + |R.secondLead (w (o+l)) (o+l)| ≤ F l) :
    |R.u (o+j) (w (o+j))| + |R.z (o+j) (w (o+j))| ≤
      Auxiliary.error o (w o) + 2*T.allowance b + ∑ l ∈ range j, F l := by
  obtain ⟨hu,hz⟩ := T.prefix hw hg hj ha hq
  have ht := sum_le_sum (s := range j) (fun l h => hf l (mem_range.mp h))
  rw [sum_add_distrib] at ht
  have hi := row_below R (show R.active (w o) from remain_active hw ha 0 (by omega)) o
  linarith [T.allow_mono b hj]

theorem grow (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) :
    Auxiliary.error (o+j) (w (o+j)) ≤
      (Auxiliary.error o (w o) + 2*T.allowance b) * exp (∑ l ∈ range j, amplification N (o+l)) := by
  apply gronwall (fun l => Auxiliary.error (o+l) (w (o+l))) (fun l => amplification N (o+l)) j
    (add_nonneg (error_nonneg _ _) (mul_nonneg (by norm_num) (T.allow_pos hb)))
    (fun _ _ => amplification_nonneg _ _)
  intro i hi
  apply error_le
  · exact add_nonneg (add_nonneg (error_nonneg _ _) (mul_nonneg (by norm_num) (T.allow_pos hb)))
      (sum_nonneg (fun l _ => mul_nonneg (amplification_nonneg _ _) (error_nonneg _ _)))
  intro R hr
  apply T.row_control hw (prefix_active hg hi) (by omega) hr hq
  intro l hl
  have h := at_time hg l (hl.trans_le hi)
  exact absolute_lead R (remain_active hw hr l hl.le)
    (T.budget _ (by omega) _ h).nonempty (T.size _ (by omega) _ h)

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a : ℝ}

def improvedZ (N j : ℕ) (I B a : ℝ) := I + B + j*((5/√(N:ℝ))*(2*a))

def improved (N o j : ℕ) (I B a : ℝ) :=
  I + 2*B + ∑ l ∈ range j,
    (2/√(N:ℝ)*improvedZ N j I B a + feedback N (o+l)*a)

namespace Control
variable (T : Control G n V J)

theorem z_control (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hq : rowQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a)
    {R : Row N} (hr : R.active (w (o+j))) :
    |R.z (o+j) (w (o+j))| ≤ improvedZ N j (Auxiliary.error o (w o)) (T.allowance b) a := by
  have hh := (T.prefix hw hg hj hr hq).2
  have he := row_below R (show R.active (w o) from remain_active hw hr 0 (by omega)) o
  have ht : ∀ l ∈ range j, |R.secondLead (w (o+l)) (o+l)| ≤ (5/√(N:ℝ)) * (2*a) := by
    intro l hl
    have hh := mem_range.mp hl
    have hs := at_time hg l hh
    exact R.second_abs (T.budget _ (by omega) _ hs).nonempty hn (ha l hh)
      (T.size _ (by omega) _ hs R (remain_active hw hr l hh.le)).2
  have hb := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,card_range] at hb
  unfold improvedZ
  linarith [T.allow_mono b hj,abs_nonneg (R.u o (w o))]

theorem improve (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a) :
    Auxiliary.error (o+j) (w (o+j)) ≤
      improved N o j (Auxiliary.error o (w o)) (T.allowance b) a := by
  have hi := error_nonneg o (w o)
  have ht := T.allow_pos hb
  unfold improved
  apply error_le
  · apply add_nonneg (by positivity)
    apply sum_nonneg
    intro l _
    have hf := feedback_nonneg N (o+l)
    unfold improvedZ
    positivity
  intro R hr
  apply T.row_control hw hg hj hr hq
  intro l hl
  have hs := at_time hg l hl
  have hr' := remain_active hw hr l hl.le
  have he := T.z_control hw (prefix_active hg hl.le) (by omega) hq hn
    (fun i h => ha i (h.trans hl)) hr'
  apply (combined_lead R hr' (T.budget _ (by omega) _ hs).nonempty
    (T.size _ (by omega) _ hs) hn (ha l hl)).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  unfold improvedZ
  gcongr

end Control
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a : ℝ}

def logQuiet (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (b : ℝ) (w : Stream (ZMod N)) :=
  quiet G univ (fun _ : Unit => logJump) n 0 b w

def logCap (N j : ℕ) (δ : ℝ) := 2*δ + (3*(j:ℝ)/N + 3/(2*N))

structure LogControl (T : Control G n V J) : Prop where
  jump : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    logCap N i (T.budget i hi s hs).δ ≤ T.jump i
  variance : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    T.jump i * logCap N i (T.budget i hi s hs).δ ≤ T.variance i
  cost : ∀ i, ∀ hi : i < n, ∀ s, ∀ hs : G i s,
    let R := T.budget i hi s hs
    logPrice s R.B R.V R.δ ≤ T.bias i

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem noise :
    NoiseBudget G logJump n 0 V J := by
  have hv : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hv,?_⟩
  intro i _ hi s hs
  rw [zero_add] at hi
  let R := T.budget i hi s hs
  have hh : ∀ y ∈ available s, |logJump i s (insert y s)| ≤ logCap N i R.δ := by
    intro y hy
    rw [logJump_eq]
    apply (abs_add_le _ _).trans
    exact add_le_add (log_remainder s R.rows.degree R.rows.half hy).2.2
      (abs_of_nonneg (by positivity)).le
  refine ⟨R.rows.degree.1,T.cap i hi,fun y hy => (hh y hy).trans (L.jump i hi s hs),?_⟩
  have h := step_mono (f := fun t => |logJump i s t|) (g := fun _ => logCap N i R.δ) R.rows.degree.1 hh
  rw [step_const] at h
  exact (mul_le_mul_of_nonneg_left h R.jump).trans (L.variance i hi s hs)

include L in
theorem probability (hb : 0 < b) :
    expect n ∅ (fun w => mark (¬logQuiet G n b w)) ≤
      2*exp (-(b^2)/(4*V+2*b*(2*J))) := by
  have h := noise_union (G := G) (f := fun _ : Unit => logJump)
    univ (fun _ _ => L.noise) n le_rfl ∅ hb
  simpa only [logQuiet,card_univ,Fintype.card_unit,Nat.cast_one,one_mul] using h

include L in
theorem growth (hg : activeUntil G 0 (o+j) w) (hj : o+j ≤ n) (hq : logQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a) :
    |logRow (o+j) (w (o+j))| ≤ |logRow o (w o)| + T.allowance b + j*(a/√(N:ℝ)) := by
  let F := fun i => logRow (o+i) (w (o+i))
  let m := fun l => lpMean (ordinarySet (w (o+l))) (uRow (o+l) (w (o+l)))
  let f := fun l => -(m l / √(N:ℝ))
  have hd : ∀ l < j, |step (w (o+l)) (logJump (o+l) (w (o+l))) - f l| ≤ T.bias (o+l) := by
    intro l hl
    have hs := at_time hg l hl
    let R := T.budget (o+l) (by omega) _ hs
    unfold f
    rw [sub_neg_eq_add]
    exact (R.rows.log_bound R.nonempty _).trans (L.cost _ (by omega) _ hs)
  have he := accumulated_error hq hj hg (fun _ => F 0) (fun i _ => f i)
    (fun i => T.bias (o+i)) () (mem_univ _) hd
  have hsum : (∑ l ∈ range j, logJump (o+l) (w (o+l)) (w (o+l+1))) = F j - F 0 :=
    sum_range_sub F j
  unfold accumulated at he
  rw [hsum,add_sub_cancel] at he
  have hf : ∀ l ∈ range j, |f l| ≤ a/√(N:ℝ) := by
    intro l hl
    have hs := at_time hg l (mem_range.mp hl)
    have hlt := mem_range.mp hl
    have hne := (T.budget (o+l) (by omega) _ hs).nonempty
    have ht := lpMean_le hne (by norm_num : (1:ℝ) ≤ 1) (uRow (o+l) (w (o+l)))
    unfold f
    rw [abs_neg,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply ht.trans
    apply le_trans (b := lpSize (ordinarySet (w (o+l))) 1 (fun _ => a))
    · apply lpSize_mono (by norm_num)
      intro x hx
      rw [abs_of_nonneg hn]
      exact ha l (mem_range.mp hl) x hx
    rw [lpSize_constant hne (by norm_num),abs_of_nonneg hn]
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  have hh := (abs_add_le (F j - ∑ l ∈ range j, f l) _).trans (add_le_add he ht)
  rw [sub_add_cancel] at hh
  apply hh.trans
  rw [add_assoc (|F 0|) (2*b)]
  exact add_le_add (add_le_add le_rfl (T.allow_mono b hj)) le_rfl

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a I : ℝ}

def tight (i : ℕ) (s : Finset (ZMod N)) (I : ℝ) : Prop :=
  error i s ≤ I ∧ |logRow i s| ≤ I

def update (N o j : ℕ) (I B a : ℝ) :=
  max (improved N o j I B a) (I + B + j*(a/√(N:ℝ)))

def rowLimit (N o j : ℕ) (I B : ℝ) :=
  (I+2*B)*exp (∑ l ∈ range j, amplification N (o+l))

def extend (N o j : ℕ) (I B : ℝ) :=
  max (rowLimit N o j I B) (I + B + j*(rowLimit N o j I B/√(N:ℝ)))

theorem limit_mono (N o : ℕ) {l j : ℕ} (hl : l ≤ j) {I B : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ B) :
    rowLimit N o l I B ≤ rowLimit N o j I B := by
  unfold rowLimit
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (fun _ _ _ => amplification_nonneg _ _))

theorem extend_mono (N o : ℕ) {l j : ℕ} (hl : l ≤ j) {I B : ℝ} (hi : 0 ≤ I) (hb : 0 ≤ B) :
    extend N o l I B ≤ extend N o j I B := by
  have he := limit_mono N o hl hi hb
  have hp : 0 ≤ rowLimit N o j I B := by unfold rowLimit;positivity
  unfold extend
  apply max_le_max he
  apply add_le_add le_rfl
  exact mul_le_mul (Nat.cast_le.mpr hl) (div_le_div_of_nonneg_right he (sqrt_nonneg _))
    (by unfold rowLimit;positivity) (by positivity)

theorem tight.le (h : tight j (w j) a) (ha : a ≤ I) : tight j (w j) I :=
  ⟨h.1.trans ha,h.2.trans ha⟩

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem old (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hn : 0 ≤ a) (ha : ∀ l < j, ordinaryTight (o+l) (w (o+l)) a)
    (hi : tight o (w o) I) :
    tight (o+j) (w (o+j)) (update N o j I (T.allowance b) a) := by
  have hs : ∀ l < j, ∀ x ∈ ordinarySet (w (o+l)), |uRow (o+l) (w (o+l)) x| ≤ a :=
    fun l hl x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (ha l hl x hx)
  refine ⟨le_trans (T.improve hw hg hj hb hq hn hs) (le_trans ?_ (le_max_left _ _)),
    le_trans (L.growth hg hj hlog hn hs) (le_trans ?_ (le_max_right _ _))⟩
  · unfold improved improvedZ
    have h := hi.1
    gcongr
  have h := hi.2
  gcongr

include L in
theorem grow (hw : Monotone w) (hg : activeUntil G 0 (o+j) w)
    (hj : o+j ≤ n) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hi : tight o (w o) I) :
    tight (o+j) (w (o+j)) (extend N o j I (T.allowance b)) := by
  have hi' := (error_nonneg _ _).trans hi.1
  have ha := T.allow_pos hb
  have hp : 0 ≤ rowLimit N o j I (T.allowance b) := by unfold rowLimit;positivity
  have hs : ∀ l ≤ j, error (o+l) (w (o+l)) ≤ rowLimit N o j I (T.allowance b) := by
    intro l hl
    apply (T.grow hw (prefix_active hg hl) (by omega) hb hq).trans
    apply le_trans _ (limit_mono N o hl hi' ha)
    exact mul_le_mul_of_nonneg_right (add_le_add hi.1 le_rfl) (exp_pos _).le
  have ho := L.growth hg hj hlog hp (fun l hl x hx =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans ((ordinary_below hx _).trans (hs l hl.le)))
  exact ⟨(hs j le_rfl).trans (le_max_left _ _),
    ho.trans ((add_le_add (add_le_add hi.2 le_rfl) le_rfl).trans (le_max_right _ _))⟩

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {w : Stream (ZMod N)} {n j o : ℕ} {V J b a I : ℝ}

def failedAt (G A : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (w : Stream (ZMod N)) : Prop :=
  ∃ i ≤ n, activeUntil G 0 i w ∧ ¬ A i (w i)

omit [NeZero N] in
theorem safe_below (hg : safe G 0 n w) (hj : j ≤ n) : G j (w j) := by
  simpa using hg j hj

omit [NeZero N] in
theorem certify (A : ℕ → Finset (ZMod N) → Prop) (hA : ¬failedAt G A n w)
    (h : ∀ i ≤ n, activeUntil G 0 i w → A i (w i) → G i (w i)) : safe G 0 n w := by
  have he : ∀ i ≤ n, G i (w i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have ht : activeUntil G 0 i w := fun j hj => by simpa using ih j hj (hj.le.trans hi)
      exact h i hi ht (by by_contra hn;exact hA ⟨i,hi,ht,hn⟩)
  exact fun i hi => by simpa using he i hi

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem continue_from (A : ℕ → Finset (ZMod N) → Prop)
    (hw : Monotone w) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hA : ¬failedAt G A n w) (hi : tight o (w o) I)
    (hold : ∀ i < o, G i (w i))
    (close : ∀ i, o ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N o (n-o) I (T.allowance b)) → G i s) :
    safe G 0 n w := by
  apply certify A hA
  intro i hi' hg ha
  by_cases h : i < o
  · exact hold i h
  have ho : o ≤ i := le_of_not_gt h
  apply close i ho hi' _ ha
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ho
  exact (L.grow hw hg hi' hb hq hlog hi).le
    (extend_mono N o (by omega) ((error_nonneg _ _).trans hi.1) (T.allow_pos hb))

include L in
theorem restart (A : ℕ → Finset (ZMod N) → Prop)
    (hw : Monotone w) (hb : 0 ≤ b) (hq : rowQuiet G n b w) (hlog : logQuiet G n b w)
    (hA : ¬failedAt G A n w) (hi : tight o (w o) I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, G i (w i))
    (hn : 0 ≤ a) (ha : ∀ l < j, ordinaryTight (o+l) (w (o+l)) a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    safe G 0 n w := by
  have hg : activeUntil G 0 (o+j) w := fun i h => by simpa using hold i h
  exact L.continue_from A hw hb hq hlog hA (L.old hw hg hj hb hq hlog hn ha hi) hold close

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def loss (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) :=
  1 - restricted G (fun _ => 1) n 0 ∅

def prob (n : ℕ) (F : Stream (ZMod N) → Prop) :=
  expect n ∅ (fun w => mark (F w))

theorem prob_union {F A B : Stream (ZMod N) → Prop}
    (h : ∀ w, w 0 = ∅ → Monotone w → F w → A w ∨ B w) :
    prob n F ≤ prob n A + prob n B := by
  have he := expect_linear n (∅ : Finset (ZMod N)) (fun w => mark (A w)) (fun w => mark (B w)) 1
  simp only [one_mul] at he
  unfold prob
  rw [← he]
  apply expect_supported
  intro w hw hm
  have ht := h w hw (monotone_nat_of_le_succ hm)
  unfold mark
  split_ifs <;> norm_num
  tauto

theorem prob_loss (G : ℕ → Finset (ZMod N) → Prop) (hj : j ≤ n) :
    prob n (fun w => ¬safe G 0 j w) = loss G j := by
  have he : (fun w => mark (¬safe G 0 j w)) =
      (fun w => 1 + (-1:ℝ)*(if safe G 0 j w then 1 else 0)) := by
    funext w
    by_cases hp : safe G 0 j w <;> norm_num [mark,hp]
  unfold prob loss
  rw [he,expect_linear,Paths.expect_const,expect_restricted G 0 j n hj ∅ (fun _ => 1)]
  ring

def penalty (N : ℕ) (V J b : ℝ) :=
  (16*N+2)*exp (-(b^2)/(4*V+2*b*(2*J)))

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem union (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b) (F : Stream (ZMod N) → Prop)
    (h : ∀ w, w 0 = ∅ → Monotone w → rowQuiet G n b w → logQuiet G n b w →
      ¬failedAt G A n w → ¬F w → safe G 0 n w) :
    loss G n ≤ prob n F + (prob n (failedAt G A n) + penalty N V J b) := by
  let quietFail := fun w => ¬rowQuiet G n b w ∨ ¬logQuiet G n b w
  have hq : prob n quietFail ≤ penalty N V J b := by
    apply (prob_union (A := fun w => ¬rowQuiet G n b w)
      (B := fun w => ¬logQuiet G n b w) (fun _ _ _ h => h)).trans
    apply (add_le_add (T.simultaneous hb) (L.probability hb)).trans
    unfold penalty
    exact le_of_eq (by ring)
  let U := fun w => failedAt G A n w ∨ quietFail w
  have hu : prob n U ≤ prob n (failedAt G A n) + penalty N V J b :=
    (prob_union (A := failedAt G A n) (B := quietFail) (fun _ _ _ h => h)).trans
      (add_le_add le_rfl hq)
  rw [← prob_loss G (le_refl n)]
  apply le_trans _ (add_le_add le_rfl hu)
  apply prob_union
  intro w hw hm he
  by_contra! hn
  apply he
  unfold U quietFail at hn
  exact h w hw hm (by tauto) (by tauto) (by tauto) hn.1

end LogControl
end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace LogControl
variable {T : Control G n V J} (L : LogControl T)

include L in
theorem initial_loss (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (close : ∀ i ≤ n, ∀ s, A i s → tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    loss G n ≤ prob n (failedAt G A n) + penalty N V J b := by
  have he : prob n (fun _ : Stream (ZMod N) => False) = 0 := by simp [prob,mark,Paths.expect_const]
  rw [← zero_add (prob n _ + _),← he]
  apply L.union A hb
  intro w hw hm hq hlog ha _
  apply L.continue_from (o := 0) A hm hb.le hq hlog ha (by rw [hw];exact hi) (by omega)
  exact fun i _ h => close i h

include L in
theorem restart_loss (A : ℕ → Finset (ZMod N) → Prop) (hb : 0 < b)
    (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s)
    (hn : 0 ≤ a) (ha : ∀ l < j, ∀ s, P (o+l) s → ordinaryTight (o+l) s a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    loss G n ≤ loss P (o+j) + (prob n (failedAt G A n) + penalty N V J b) := by
  rw [← prob_loss P hj]
  apply L.union A hb
  intro w _ hm hq hlog hA hf
  have hp := not_not.mp hf
  exact L.restart A hm hb.le hq hlog hA (hi _ (safe_below hp (by omega))) hj
    (fun i hil => hold i hil _ (safe_below hp hil.le)) hn
    (fun l hl => ha l hl _ (safe_below hp (by omega))) close

end LogControl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def refineRows (G : ℕ → Finset (ZMod N) → Prop) (o : ℕ) (a : ℝ) :=
  fun i s => G i s ∧ (o ≤ i → ordinaryTight i s a)

theorem refined_loss (q : ℕ) (r err : ℕ → ℝ) {K : ℝ}
    (hi : ∀ s, G o s → tight o s I)
    (he : ∀ l ≤ j, limitError N q l I b K r err ≤ a) :
    loss (refineRows G o a) (o+j) ≤ loss G (o+j) +
      prob (o+j) (escapes G o j q I b K r err) := by
  rw [← prob_loss G (le_refl (o+j)),← prob_loss (refineRows G o a) (le_refl (o+j))]
  apply prob_union
  intro w _ _ hn
  by_cases hg : safe G 0 (o+j) w
  · right
    refine ⟨fun x hx => (ordinary_below hx o).trans (hi _ (safe_below hg (by omega))).1,?_⟩
    by_contra h
    apply hn
    intro l hl
    rw [zero_add]
    refine ⟨safe_below hg hl,?_⟩
    intro ho
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ho
    have ht : t ≤ j := by omega
    have ha : activeUntil G 0 (o+t) w :=
      fun i hi' => by simpa using safe_below hg (hi'.le.trans hl)
    have hgood : ordinaryTight (o+t) (w (o+t)) (limitError N q t I b K r err) := by
      by_contra hbad
      exact h ⟨t,ht,ha,hbad⟩
    exact fun x hx => (hgood x hx).trans (he t ht)
  exact Or.inl hg

theorem loss_mono (h : j ≤ n) : loss G j ≤ loss G n := by
  rw [← prob_loss G h,← prob_loss G (le_refl n)]
  apply expect_supported
  intro w _ _
  have hs : safe G 0 n w → safe G 0 j w := fun hg i hi => hg i (hi.trans h)
  unfold mark
  split_ifs <;> norm_num
  tauto

theorem loss_nonneg (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) : 0 ≤ loss G n := by
  rw [← prob_loss G (le_refl n),← Paths.expect_const n (∅ : Finset (ZMod N)) 0]
  apply expect_supported
  intro w _ _
  unfold mark
  split <;> norm_num

structure Refinement (G : ℕ → Finset (ZMod N) → Prop) (o j : ℕ) (I a p : ℝ) where
  q : ℕ
  d : ℕ → ℝ
  c : ℕ → ℝ
  δ : ℕ → ℝ
  h : ℕ → ℕ
  r : ℕ → ℝ
  ω : ℕ → ℝ
  e : ℕ → ℝ
  K : ℝ
  b : ℝ
  V : ℝ
  J : ℝ
  hb : 0 < b
  hi : 0 ≤ I
  hc : 0 ≤ K
  T : TimeBudget G (o+j) V J
  hw : ∀ l < j, 0 ≤ ω (o+l)
  hrows : ∀ i < j, ∀ s, G (o+i) s →
    ∃ R : DriftRows s (h (o+i)) q (d (o+i)) (c (o+i)) (δ (o+i)),
      0 ≤ r i ∧ 0 ≤ ω (o+i) ∧
      growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (o+i)
  B : ∀ l ∈ interval o j, Moment G l (h l) (d l) (c l) (δ l)
  ht : ∀ l, ∀ hl : l ∈ interval o j, p + (B l hl).excess ≤ e l
  bound : ∀ l ≤ j, limitError N q l I b K r (fun i => T.bias (o+i)) ≤ a

namespace Refinement
variable {p : ℝ} (R : Refinement G o j I a p)

def price := 4*N*exp (-(R.b^2)/(4*R.V+2*R.b*(2*R.J))) + ∑ i ∈ interval o j, R.ω i * R.e i

theorem estimate (hp : loss G (o+j) ≤ p) (hi : ∀ s, G o s → tight o s I) :
    loss (refineRows G o a) (o+j) ≤ loss G (o+j) + R.price := by
  apply (refined_loss R.q R.r (fun i => R.T.bias (o+i)) hi R.bound).trans
  exact add_le_add le_rfl (ordinary_of_local_counts G o j R.q R.d R.c R.δ R.h R.r R.ω R.e
    R.hb R.hi R.hc R.T R.hw R.hrows R.B (fun l hl => (add_le_add (le_trans (loss_mono (by
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hl
      exact Nat.add_le_add_left (mem_range.mp hi').le o)) hp) le_rfl).trans (R.ht l hl)))

end Refinement

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

inductive Chain (N : ℕ) [NeZero N] : (ℕ → Finset (ZMod N) → Prop) → ℕ → ℝ → Prop
| initial {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {V J b I : ℝ}
    (A : ℕ → Finset (ZMod N) → Prop)
    {T : Control G n V J} (L : LogControl T) (hb : 0 < b)
    (hi : tight 0 (∅ : Finset (ZMod N)) I)
    (close : ∀ i ≤ n, ∀ s, A i s → tight i s (extend N 0 n I (T.allowance b)) → G i s) :
    Chain N G n (prob n (failedAt G A n) + penalty N V J b)
| grow {P G : ℕ → Finset (ZMod N) → Prop} {n o j : ℕ} {p V J b I a : ℝ}
    (previous : Chain N P (o+j) p) (R : Refinement P o j I a p)
    (A : ℕ → Finset (ZMod N) → Prop)
    {T : Control G n V J} (L : LogControl T) (hb : 0 < b)
    (hi : ∀ s, P o s → tight o s I)
    (hj : o+j ≤ n) (hold : ∀ i < o+j, ∀ s, P i s → G i s) (hn : 0 ≤ a)
    (close : ∀ i, o+j ≤ i → i ≤ n → ∀ s, A i s →
      tight i s (extend N (o+j) (n-(o+j)) (update N o j I (T.allowance b) a) (T.allowance b)) →
        G i s) :
    Chain N G n (p + R.price + (prob n (failedAt G A n) + penalty N V J b))
| loosen {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {p p' : ℝ}
    (h : Chain N G n p) (hle : p ≤ p') : Chain N G n p'

theorem Chain.bound {p : ℝ} (h : Chain N G n p) : loss G n ≤ p := by
  induction h with
  | initial A L hb hi close => exact L.initial_loss A hb hi close
  | grow previous R A L hb hi hj hold hn close ih =>
    have h := R.estimate ih hi
    apply le_trans _ (add_le_add (h.trans (add_le_add ih le_rfl)) le_rfl)
    exact L.restart_loss A hb (fun s hs => hi s hs.1) hj (fun i hl s hs => hold i hl s hs.1)
      hn (fun _ _ _ hs => hs.2 (by omega)) close
  | loosen _ hle ih => exact ih.trans hle

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths
noncomputable section

theorem bennett_of_restarts
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hmoment : ∀ᶠ k in Filter.atTop,
      ∃ B : Moment (trackingGuard r g k) (cutoff r k) (w k) (d k) (b k) (δ k),
        B.excess ≤ z k)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (price : ℕ → ℝ) (hprice : Filter.Tendsto price Filter.atTop (nhds 0))
    (hchain : ∀ᶠ k in Filter.atTop, Auxiliary.Chain (2*(k+1))
      (trackingGuard r g k) (cutoff r k) (price k))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_moments r p d g depth M C b δ w hpar z hz hmoment hr hsmall hscale
    hsize ?_ hc hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprice ?_ ?_
  · exact Eventually.of_forall fun k => Auxiliary.loss_nonneg (trackingGuard r g k) (cutoff r k)
  filter_upwards [hchain] with k h
  exact h.bound

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

theorem prob_sum {ι : Type} (U : Finset ι) (F : ι → Stream (ZMod N) → Prop)
    (E : Stream (ZMod N) → Prop) (h : ∀ w, E w → ∃ i ∈ U, F i w) :
    prob n E ≤ ∑ i ∈ U, prob n (F i) := by
  unfold prob
  rw [← Paths.expect_sum U n ∅ (fun i w => mark (F i w))]
  apply expect_supported
  intro w _ _
  have hp : ∀ i ∈ U, 0 ≤ mark (F i w) := fun i _ => by unfold mark;split <;> norm_num
  by_cases he : E w
  · obtain ⟨i,hi,hf⟩ := h w he
    simpa only [mark,he,hf,ite_true] using single_le_sum hp hi
  simpa only [mark,he,ite_false] using sum_nonneg hp

def before (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) := fun i s => i < j → G i s

theorem observed (G : ℕ → Finset (ZMod N) → Prop) (F : Finset (ZMod N) → Prop)
    (hj : j ≤ n) :
    prob n (fun w => activeUntil G 0 j w ∧ F (w j)) =
      restricted (before G j) (indicator F) j 0 ∅ := by
  rw [← expect_restricted (before G j) 0 j n hj ∅ (indicator F)]
  unfold prob
  congr 1
  funext w
  have he : safe (before G j) 0 j w ↔ activeUntil G 0 j w :=
    ⟨fun h i hi => h i hi.le (by simpa using hi),fun h i _ hi => h i (by simpa using hi)⟩
  unfold mark indicator
  rw [he]
  split_ifs <;> norm_num <;> tauto

theorem first_failure (G A : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (p : ℕ → ℝ)
    (h : ∀ i ≤ n, restricted (before G i) (indicator fun s => ¬ A i s) i 0 ∅ ≤ p i) :
    prob n (failedAt G A n) ≤ ∑ i ∈ range (n+1), p i := by
  apply le_trans (prob_sum _ (fun i w => activeUntil G 0 i w ∧ ¬ A i (w i)) _ ?_)
  · apply sum_le_sum
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (observed G (fun s => ¬A i s) hi').le.trans (h i hi')
  rintro w ⟨i,hi,hm⟩
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hm⟩

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x : ZMod N}

theorem no_cross_selected (hx : x ∈ s) : crosses (link x) s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  have h := (mem_available.mp hb).2
  have ha' : p.1 ∈ insert p.2 s := mem_insert_of_mem ha
  have hb' := mem_insert_self p.2 s
  have hx' := mem_insert_of_mem (b := p.2) hx
  rcases hc with hc|hc|hc
  · exact h _ ha' _ hb' (hc.symm ▸ hx')
  · exact h _ ha' _ hx' (hc.symm ▸ hb')
  exact h _ hb' _ hx' (hc.symm ▸ ha')

theorem minus_selected (hx : -x ∈ s) :
    crosses (link x) s ⊆ crosses (reflection x) s := by
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hl,?_⟩,ha,hb⟩
  have h := (mem_available.mp hb).2
  have ha' : p.1 ∈ insert p.2 s := mem_insert_of_mem ha
  have hb' := mem_insert_self p.2 s
  have hx' := mem_insert_of_mem (b := p.2) hx
  rcases hc with hc|hc|hc
  · exact hc
  · exact False.elim (h _ hb' _ hx' (by rw [← hc,add_neg_cancel_right]; exact mem_insert_of_mem ha))
  exact False.elim (h _ ha' _ hx' (by rw [← hc,add_neg_cancel_right]; exact hb'))

theorem full_link_bound (hx : x ≠ 0) (hs : tight j s 1) :
    d2 (link x) s / (available s).card ≤ Row.r N j := by
  by_cases h : x ∈ s
  · rw [d2_count,no_cross_selected h,card_empty,Nat.cast_zero,zero_div]
    unfold Row.r
    positivity
  have ht : ∀ R : Row N, R.active s → crosses (link x) s ⊆ crosses R.edges s →
      d2 (link x) s / (available s).card ≤ Row.r N j := by
    intro R hr he
    have h1 : 1 ≤ R.weight := by unfold Row.weight;cases R.kind <;> norm_num
    have hu := (le_add_of_nonneg_right (abs_nonneg _)).trans ((row_below R hr j).trans hs.1)
    apply le_trans _ (R.first_scale hu)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (le_mul_of_one_le_left (R.D_pos s) h1)
    rw [R.D_count,d2_count]
    exact_mod_cast card_le_card he
  by_cases he : x = -x
  · exact ht ⟨.involution,x,hx,by simp [he.symm]⟩ ⟨h,Or.inr (by simpa [← he] using h)⟩ Subset.rfl
  by_cases hn : -x ∈ s
  · exact ht ⟨.reflection,x,hx,by simp [he]⟩ ⟨h,Or.inl rfl⟩ (minus_selected hn)
  exact ht ⟨.ordinary,x,hx,by simp [he]⟩ ⟨h,Or.inr hn⟩ Subset.rfl

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

def repPrice (N n B : ℕ) := 2*N*exp (-(B:ℝ)+exp 2*(n*Row.r N n))

theorem rep_at (B : ℕ) (hj : j ≤ n)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    restricted (before G j) (indicator fun s => ¬RepCap s B) j 0 ∅ ≤ repPrice N n B := by
  let E := fun (x : ZMod N) (w : Stream (ZMod N)) => activeUntil G 0 j w ∧
    (B ≤ (representations (fun y => x-y) (w j) : ℝ) ∨
      B ≤ (representations (fun y => y+x) (w j) : ℝ))
  let U := (univ : Finset (ZMod N)).erase 0
  let W := exp (-(B:ℝ)+exp 2*(n*Row.r N n))
  rw [← observed G _ hj]
  apply le_trans (prob_sum U E _ ?_)
  · apply le_trans (b := ∑ _ ∈ U, 2*W)
    · apply sum_le_sum
      intro x hx
      have hn := (mem_erase.mp hx).1
      have hh : ∀ i < j, ∀ s, before G j i s → available s ≠ ∅ ∧
          d2 (link x) s / (available s).card ≤ Row.r N n := by
        intro i hi s hs
        obtain ⟨he,ht⟩ := hg i (by omega) s (hs hi)
        refine ⟨he,(full_link_bound hn ht).trans ?_⟩
        unfold Row.r
        gcongr
        omega
      have ht : ∀ φ : ZMod N → ZMod N, φ = (fun y => x-y) ∨ φ = (fun y => y+x) →
          prob n (fun w => activeUntil G 0 j w ∧ B ≤ (representations φ (w j):ℝ)) ≤ W := by
        intro φ hφ
        rw [observed G (fun s => B ≤ (representations φ s:ℝ)) hj]
        apply (link_representation_tail x (before G j) (Row.r N n) B j hh φ hφ).trans
        unfold W Row.r
        gcongr
      rw [two_mul]
      apply le_trans _ (add_le_add (ht _ (Or.inl rfl)) (ht _ (Or.inr rfl)))
      exact prob_union (fun _ _ _ h => and_or_left.mp h)
    rw [sum_const,nsmul_eq_mul]
    have hU : U.card ≤ N := by simpa [ZMod.card] using card_le_univ U
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hU) (by unfold W;positivity))
    unfold repPrice W
    exact le_of_eq (by ring)
  rintro w ⟨ha,hx⟩
  by_contra hn
  apply hx
  constructor
  · intro x h
    by_contra! hh
    exact hn ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩,ha,Or.inl (Nat.cast_le.mpr hh.le)⟩
  intro x h
  by_contra! hh
  exact hn ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩,ha,Or.inr (Nat.cast_le.mpr hh.le)⟩

theorem rep_failure (B : ℕ)
    (hg : ∀ i < n, ∀ s, G i s → available s ≠ ∅ ∧ tight i s 1) :
    prob n (failedAt G (fun _ s => RepCap s B) n) ≤ (n+1:ℕ)*repPrice N n B := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    first_failure G (fun _ s => RepCap s B) n (fun _ => repPrice N n B) (fun _ h => rep_at B h hg)

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

def labels (i : ι) := X i ∪ Y i

def hits (s : Finset (ZMod N)) := U.filter fun i => X i ⊆ s ∧ Y i ⊆ available s

def conflict (i : ι) :=
  if i ∈ U then U.filter (fun j => ∃ x ∈ labels X Y i, x ∈ labels X Y j ∨ -x ∈ labels X Y j)
  else {i}

structure Regular (d : ℕ) (c : ℝ) : Prop where
  size : ∀ i ∈ U, (labels X Y i).card ≤ 3
  full : ∀ i ∈ U, (labels X Y i).Nonempty
  chosen : ∀ i ∈ U, (X i).card = d
  weight : ∀ i ∈ U, coeff (labels X Y i) ∅ = c
  fiber : ∀ x, (U.filter (fun i => x ∈ labels X Y i)).card ≤ 9

variable {X Y U} {d : ℕ} {c : ℝ}

omit [NeZero N] in
theorem conflict_symm (i j : ι) (h : j ∈ conflict X Y U i) : i ∈ conflict X Y U j := by
  unfold conflict at *
  split at h
  next hi =>
    obtain ⟨hj,x,hx,h⟩ := mem_filter.mp h
    simp only [hj,ite_true]
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases h with ha|ha
    · exact ⟨x,ha,Or.inl hx⟩
    exact ⟨-x,ha,Or.inr (by simpa using hx)⟩
  have he := mem_singleton.mp h
  subst j
  simp_all

namespace Regular
variable (H : Regular X Y U d c)

include H in
omit [NeZero N] in
theorem refl (i : ι) : i ∈ conflict X Y U i := by
  unfold conflict
  split
  next hi =>
    obtain ⟨x,hx⟩ := H.full i hi
    exact mem_filter.mpr ⟨hi,x,hx,Or.inl hx⟩
  exact mem_singleton_self _

include H in
omit [NeZero N] in
theorem degree (i : ι) : (conflict X Y U i).card ≤ 54 := by
  unfold conflict
  split
  next hi =>
    let W := fun x => U.filter (fun j => x ∈ labels X Y j)
    let S := labels X Y i
    have hs : U.filter (fun j => ∃ x ∈ S, x ∈ labels X Y j ∨ -x ∈ labels X Y j) ⊆
        S.biUnion (fun x => W x ∪ W (-x)) := by
      intro j hj
      obtain ⟨h,x,hx,he⟩ := mem_filter.mp hj
      exact mem_biUnion.mpr ⟨x,hx,mem_union.mpr (he.imp (fun hx => mem_filter.mpr ⟨h,hx⟩)
        (fun hx => mem_filter.mpr ⟨h,hx⟩))⟩
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    have he : ∀ x ∈ S, (W x ∪ W (-x)).card ≤ 18 :=
      fun x _ => (card_union_le _ _).trans (Nat.add_le_add (H.fiber x) (H.fiber (-x)))
    apply (sum_le_sum he).trans
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 18 (H.size i hi)
  simp

end Regular
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

omit [NeZero N] [DecidableEq ι] in
theorem label_union (b : Finset ι) : b.biUnion (labels X Y) = b.biUnion X ∪ b.biUnion Y := by
  ext x
  simp only [mem_biUnion,mem_union,labels]
  grind

namespace Regular
variable {X Y U} {d : ℕ} {c : ℝ} (H : Regular X Y U d c)
include H in
omit [NeZero N] in
theorem packed {b : Finset ι} (hb : b ⊆ U) (hp : Packed (conflict X Y U) b) :
    (b.biUnion X).card = b.card*d ∧ (b.biUnion (labels X Y)).card ≤ b.card*3 ∧
    coeff (b.biUnion (labels X Y)) ∅ = (b.card:ℝ)*c := by
  induction b using Finset.induction_on with
  | empty => simp [coeff]
  | @insert i b hi ih =>
    have ha := hb (mem_insert_self i b)
    have hs : b ⊆ U := (subset_insert _ _).trans hb
    have ht : Packed (conflict X Y U) b :=
      fun x hx y hy => hp _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy)
    obtain ⟨h1,h2,h3⟩ := ih hs ht
    have hsep : ∀ x ∈ labels X Y i, ∀ y ∈ b.biUnion (labels X Y), x ≠ y ∧ -x ≠ y := by
      intro x hx y hy
      obtain ⟨k,hk,hyk⟩ := mem_biUnion.mp hy
      have hh : k ∉ conflict X Y U i := by
        intro hn
        have he := hp i (mem_insert_self _ _) k (mem_insert_of_mem hk) hn
        exact hi (he.symm ▸ hk)
      simp only [conflict,ha,ite_true] at hh
      exact ⟨fun he => hh (mem_filter.mpr ⟨hs hk,x,hx,Or.inl (he.symm ▸ hyk)⟩),
        fun he => hh (mem_filter.mpr ⟨hs hk,x,hx,Or.inr (he.symm ▸ hyk)⟩)⟩
    have hd : Disjoint (X i) (b.biUnion X) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hh : x ∈ b.biUnion (labels X Y) := by rw [label_union];exact mem_union_left _ hy
      exact (hsep _ (mem_union_left _ hx) x hh).1 rfl
    rw [biUnion_insert,biUnion_insert,card_insert_of_notMem hi,card_union_of_disjoint hd,
      H.chosen i ha,h1,coeff_union _ _ _ hsep,H.weight i ha,h3]
    refine ⟨by ring,(card_union_le _ _).trans ?_,by push_cast;ring⟩
    have := H.size i ha
    omega

end Regular
end Witness

end Auxiliary
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {ι : Type} [DecidableEq ι]
namespace Witness
variable (X Y : ι → Finset (ZMod N)) (U : Finset ι)

def joint (j h d : ℕ) (c τ ν ε : ℝ) :=
  (j:ℝ)^(h*d) * exp (ε + (h*d:ℕ)*ν + (3*((h*d:ℕ):ℝ)-h*c)*τ) *
    (1+(j:ℝ)*exp (ν+2*τ))^(h*3)

namespace Regular
variable {X Y U} {d h k : ℕ} {c L δ Δ : ℝ} {τ err : ℕ → ℝ}
    (H : Regular X Y U d c) (O : OrbitGuard G τ err L δ Δ k j)

include H O in
theorem joint_bound (hc : 6*h ≤ k) (b : Finset ι) (hb : b ⊆ U)
    (he : b.card = h) (hp : Packed (conflict X Y U) b) :
    restricted G (indicator fun t => b ⊆ hits X Y U t) j 0 ∅ ≤
      joint j h d c (τ j) (-L+δ+3*k*Δ) (∑ i ∈ range j, err i) := by
  obtain ⟨h1,h2,h3⟩ := H.packed hb hp
  rw [label_union,he] at h2 h3
  rw [he] at h1
  have hu : 2*(b.biUnion X ∪ b.biUnion Y).card ≤ k := by omega
  apply le_trans _ ((O.probability _ _ hu).trans ?_)
  · apply restricted_mono
    intro t
    have ht : b ⊆ hits X Y U t → b.biUnion X ⊆ t ∧ b.biUnion Y ⊆ available t := by
      intro hs
      constructor
      · intro x hx
        obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp (hs hi)).2.1 ha
      intro x hx
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (hs hi)).2.2 ha
    unfold indicator
    split_ifs <;> norm_num
    tauto
  have hw : orbitCoeff (b.biUnion X) (b.biUnion Y) ∅ = h*c := by
    simpa [orbitCoeff,pending,coeff] using h3
  unfold table joint
  rw [h1,hw]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  exact (card_le_card sdiff_subset).trans (card_image_le.trans h2)

include H O in
theorem tail (hc : 6*h ≤ k) (m : ℕ) :
    ((m+1-h : ℕ) : ℝ)^h *
      restricted G (indicator fun t => 54*m ≤ (hits X Y U t).card) j 0 ∅ ≤
      (U.card:ℝ)^h * joint j h d c (τ j) (-L+δ+3*k*Δ) (∑ i ∈ range j, err i) :=
  matching_power_tail G ∅ j 0 U (hits X Y U) (fun _ => filter_subset _ _)
    (conflict X Y U) 54 H.refl conflict_symm H.degree h m (by decide) _
    (by unfold joint;positivity) (H.joint_bound O hc)

end Regular
end Witness

end Auxiliary
end
end Response.SumFree
