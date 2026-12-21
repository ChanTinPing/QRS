module

public import RegularMarkedAtoms
@[expose] public section

/-! Exact exposure inside a colour-compatible matching. The available
opposite class excludes both endpoints of all previously fixed pairs,
as well as the current socket for a self-reversing label. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {U A : Type} [Fintype U] [DecidableEq U]
    (τ : U → U) (rev : A → A) (c : U → A)

def aligned (σ : Perm U) := ∀ i, c (mate τ σ i) = rev (c i)

def matchCount (L : List (U × U)) : ℝ :=
  ∑ σ : Perm U, if aligned τ rev c σ ∧ holds τ L σ then (1:ℝ) else 0

def available (a : U) (L : List (U × U)) (b : U) :=
  (univ.filter (fun i => c i = c b)) \ (a :: endpoints L).toFinset

omit [Fintype U] [DecidableEq U] in
theorem aligned_perm (σ π : Perm U) (c' : U → A) (h : ∀ i, c' (π i) = c i) :
    aligned τ rev c' (π * σ) ↔ aligned τ rev c σ := by
  constructor
  · intro a i
    simpa only [transport,h] using a (π i)
  · intro a u
    obtain ⟨i,rfl⟩ := π.surjective u
    rw [transport,h,h,a]

theorem matches_swap (L : List (U × U)) {a b u : U}
    (ab : a ≠ b) (au : a ≠ u) (hb : b ∉ endpoints L) (hu : u ∉ endpoints L)
    (hc : c u = c b) :
    matchCount τ rev c ((a,b)::L) = matchCount τ rev c ((a,u)::L) := by
  let π := swap b u
  have fix (i) (hi : i ∈ endpoints L) : π i = i :=
    swap_apply_of_ne_of_ne (fun e => hb (e ▸ hi)) (fun e => hu (e ▸ hi))
  have preserve (i) : c (π i) = c i := by
    by_cases h : i = b
    · simpa [π,h] using hc
    by_cases t : i = u
    · simp [π,t,hc]
    rw [show π i = i from swap_apply_of_ne_of_ne h t]
  unfold matchCount
  rw [← Equiv.sum_comp (Equiv.mulLeft π)
    (fun σ => if aligned τ rev c σ ∧ holds τ ((a,u)::L) σ then (1:ℝ) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  have ma := transport τ σ π a
  rw [show π a = a from swap_apply_of_ne_of_ne ab au] at ma
  have mb : mate τ (π*σ) a = u ↔ mate τ σ a = b := by
    rw [ma,show u = π b from (swap_apply_left b u).symm]
    exact π.injective.eq_iff
  simp only [Equiv.coe_mulLeft,holds_cons,transport_pins τ σ π L fix,mb,
    aligned_perm τ rev c σ π c preserve]

theorem matches_step (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    {L : List (U × U)} {a b : U} (nd : (endpoints ((a,b)::L)).Nodup) :
    matchCount τ rev c ((a,b)::L) =
      (if c b = rev (c a) then ((available c a L b).card:ℝ)⁻¹ else 0) *
        matchCount τ rev c L := by
  change (a :: b :: endpoints L).Nodup at nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨ab,ha⟩,hb,_⟩ := nd
  split
  next ok =>
    let S := available c a L b
    have mem (i : U) : i ∈ S ↔ c i = c b ∧ i ∉ a :: endpoints L := by
      simp only [S,available,mem_sdiff,mem_filter,mem_univ,true_and,List.mem_toFinset]
    have pos : (0:ℝ) < S.card := by
      exact_mod_cast card_pos.mpr ⟨b,(mem b).mpr ⟨rfl,by simp [Ne.symm ab,hb]⟩⟩
    rw [← div_eq_inv_mul,eq_div_iff pos.ne',mul_comm,← nsmul_eq_mul,← sum_const]
    calc
      _ = ∑ u ∈ S, matchCount τ rev c ((a,u)::L) := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨h,t⟩ := (mem u).mp hu
        simp only [List.mem_cons,not_or] at t
        exact matches_swap τ rev c L ab (Ne.symm t.1) hb t.2 h
      _ = _ := by
        unfold matchCount
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        by_cases a₀ : aligned τ rev c σ
        · by_cases h : holds τ L σ
          · have hs : mate τ σ a ∈ S := (mem _).mpr ⟨(a₀ a).trans ok.symm,
              mate_free τ inv free h ha⟩
            simp [holds_cons,a₀,h,hs]
          · simp [holds_cons,h]
        · simp [a₀]
  next bad =>
    rw [zero_mul]
    refine sum_eq_zero fun σ _ => ite_eq_right fun h => ?_
    have e := (holds_cons τ a b L σ).mp h.2
    exact bad (e.1 ▸ h.1 a)

def likelihood : List (U × U) → ℝ
  | [] => 1
  | (a,b)::L =>
    (if c b = rev (c a) then ((available c a L b).card:ℝ)⁻¹ else 0) * likelihood L

theorem matches_exact (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    (L : List (U × U)) (nd : (endpoints L).Nodup) :
    matchCount τ rev c L = likelihood rev c L * matchCount τ rev c [] := by
  induction L with
  | nil => simp [likelihood]
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    rw [matches_step τ rev c inv free nd,likelihood,ih, mul_assoc]
    exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2

end Response.Regular.PairingLimit.Planted
