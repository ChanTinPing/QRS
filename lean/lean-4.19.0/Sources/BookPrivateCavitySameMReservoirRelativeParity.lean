module

public import BookPrivateCavitySameMReservoirLocalLimit
public import Mathlib.RingTheory.RootsOfUnity.Complex
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology
open Filter Set

theorem relative_parity_from_scaled_error (Z W P : ℕ→ℂ) (b T : ℕ→ℝ)
    (hb : ∀ n,0<b n) (hZ : ∀ n,Z n≠0)
    (hError : ∀ n,‖P n-2*W n‖≤‖Z n‖*T n)
    (hT : Tendsto (fun n => b n*T n) atTop (𝓝 0))
    (limit : ℂ) (hLim₀ : limit≠0)
    (hMain : Tendsto (fun n => (b n:ℂ)*(W n/Z n)) atTop (𝓝 limit)) :
    Tendsto (fun n => P n/W n) atTop (𝓝 2) := by
  let U (n : ℕ) := (b n:ℂ)*((P n-2*W n)/Z n)
  let D (n : ℕ) := (b n:ℂ)*(W n/Z n)
  have hU : Tendsto U atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · exact Eventually.of_forall fun n => norm_nonneg _
    · exact Eventually.of_forall fun n => by
        unfold U
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb n).le,norm_div]
        apply mul_le_mul_of_nonneg_left _ (hb n).le
        exact (div_le_iff₀ (norm_pos_iff.mpr (hZ n))).mpr (by simpa [mul_comm] using hError n)
  have hD : Tendsto D atTop (𝓝 limit) := hMain
  have hDne : ∀ᶠ n in atTop,D n≠0 := by
    have hOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    exact hD.eventually (hOpen.mem_nhds (by simpa using hLim₀))
  have h := (hU.div hD hLim₀).const_add (2:ℂ)
  have h' : Tendsto (fun n => 2+U n/D n) atTop (𝓝 2) := by simpa using h
  apply Tendsto.congr' _ h'
  filter_upwards [hDne] with n hn
  have hnW : W n≠0 := by
    intro he
    apply hn
    simp [D,he]
  have hb' : (b n:ℂ)≠0 := by exact_mod_cast (hb n).ne'
  unfold U D
  field_simp [hb',hZ n,hnW]
  ring

variable {E V K : Type*} [DecidableEq E] [DecidableEq V] [Fintype V] [DecidableEq K]

theorem reservoir_parity_count_error_no_q (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (u v : E→V) (hUV : ∀ e∈L,u e≠v e) (p S₀ : Finset V) (heven : p.card%2=0)
    (hV : 0<Fintype.card V) (a B : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hF : ∀ e∈L,Compatible A C {e})
    (hMax : ∀ S,(crossingSet L u v S).card≤(crossingSet L u v S₀).card)
    (hCross : ∀ S : Finset V, B*((min S.card (Fintype.card V-S.card):ℕ):ℝ)≤
      ((crossingSet L u v S).card:ℝ)) (t : ℕ) (ht : t≤L.card) :
    let b₀ : ℝ := (L\crossingSet L u v S₀).card
    ‖((Fintype.card (V→Bool):ℂ) *
       (paritySizePartition L A C t (incidenceBoundary (fun e => {u e,v e})) p (fun _ => a) : ℝ))
      -2*exactSizeSigned L A C ∅ a t‖ ≤
        ‖partition L A C (fun _ => (a:ℂ))‖ *
         (2*((1+Real.exp (-(a/8)*B))^Fintype.card V-1)+
          2*Real.exp (-(a/24)*b₀)*(1+Real.exp (-(a/24)*B))^Fintype.card V) := by
  let q := L.card+1
  let ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(q:ℂ))
  have hq : q≠0 := by dsimp [q]; omega
  have hroot := Complex.isPrimitiveRoot_exp q hq
  have hζ : ‖ζ‖=1 := by
    unfold ζ
    rw [Complex.norm_exp]
    have h : ((2*(Real.pi:ℂ)*Complex.I)/(q:ℂ)).re=0 := by simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
    rw [h,Real.exp_zero]
  exact reservoir_parity_count_error Δ L A C u v hUV p S₀ heven hV a B ha hA hsmall hF
    hMax hCross t q ζ hroot hζ (by dsimp [q]; omega) (by dsimp [q]; omega)

end JSP960.BookPrivateCavity.SameM.Reservoir
