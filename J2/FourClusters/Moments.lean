module

public import J2.FourClusters.Band
public import J2.Residue.AllRoots

/-! # The global trace bounds all seven coefficients of the four-centre moments -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

def moment (ζ μ : Fin 4 → K[X]) (n : ℕ) := ∑ i, ζ i^n*μ i

structure Family (P Q : Plane K) (J : K) (ξ : Fin 4 → K) (ζ μ : Fin 4 → K[X]) : Prop where
  inj : Function.Injective ξ
  origin : ξ 0 = 0
  cube : ∀ i, i ≠ 0 → ξ i^3 = ξ 1^3
  points : ∀ i, Point P Q (ξ i) J (ζ i) (μ i)
  sparse : ∀ n j, j < 7 → (moment ζ μ n).coeff j ≠ 0 → j+3 ≤ n ∧ j+3 ≡ n [MOD 3]

theorem Data.denom (h : Data P Q f J) : MonicY P 48 :=
  OneNinetyTwo.monic_of_border (γ := 1) (m := 48) h.low (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])

theorem Data.firstBand (h : Data P Q f J) : Band P 48 := ⟨h.low,h.leftGrid⟩

theorem Data.secondBand (h : Data P Q f J) : Band Q 64 := ⟨h.high,h.rightGrid⟩

theorem Data.global (h : Data P Q f J) (w : Wheel f a b l)
    (hp : ∀ i : Fin 4, Point P Q ([0,a,b,l].get i) (J/3) (ζ i) (μ i))
    (n j : ℕ) (hj : j < 7) (hn : (moment ζ μ n).coeff j ≠ 0) :
    j+3 ≤ n ∧ j+3 ≡ n [MOD 3] := by
  have hy := ((Band.right K).pow n).mul h.secondBand
  obtain ⟨L,R,he,hl,_,hr⟩ := h.firstBand.divide h.denom (by decide) hy
  have ht : ∀ z ∈ [0,a,b,l], 0 < f.rootMultiplicity z := by intro z hz; rw [w.orders z hz]; decide
  have hh : ([0,a,b,l].map (fun z => f.rootMultiplicity z)).sum = 16 := by
    simp [w.orders 0 (by simp),w.orders a (by simp),w.orders b (by simp),w.orders l (by simp)]
  have hR : Piece P (y K^n*Q) P R (3*16) 400 :=
    whole h.denom hl ⟨L,by rw [he,add_sub_cancel_right]⟩ _
  obtain ⟨p,hp',hw⟩ := hR.all_roots h.first h.monic h.degree (by decide) (by decide)
    (by omega : j+20 < 400) w.distinct ht hh
  have hm (i : Fin 4) : p ([0,a,b,l].get i) = (ζ i^n*μ i).coeff j := by
    let z := [0,a,b,l].get i
    have hz : z ∈ [0,a,b,l] := List.get_mem ..
    have hv := hw z hz
    rw [w.orders z hz] at hv
    have hq := (hp i).read (by omega) hv
    rwa [map_pow,atCurve_y,coeff_X_pow_mul] at hq
  have hv : (moment ζ μ n).coeff j = entry R (j+20) 47 := by
    rw [moment,finsetSum_coeff]
    simp_rw [← hm]
    rw [Fin.sum_univ_four]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp'
    rw [add_assoc,add_assoc]
    exact hp'
  rw [hv] at hn
  have hg := hr.bound_grid hn
  norm_num at hg
  rw [Nat.modEq_iff_dvd]
  omega

theorem Data.family [CharZero K] [IsAlgClosed K] (h : Data P Q f J) :
    ∃ ξ ζ μ, Family P Q (J/3) ξ ζ μ := by
  obtain ⟨a,b,l,w⟩ := h.roots
  let ξ : Fin 4 → K := [0,a,b,l].get
  have he (i : Fin 4) : ∃ g L, Point P Q (ξ i) (J/3) g L :=
    h.toInput.point (w.orders (ξ i) (List.get_mem ..))
  choose ζ μ hp using he
  refine ⟨ξ,ζ,μ,List.nodup_iff_injective_get.mp w.distinct,rfl,?_,hp,h.global w hp⟩
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · rfl
  · exact w.cubeB
  exact w.cubeL

namespace Family

theorem sep (h : Family P Q J ξ ζ μ) :
    Function.Injective (fun i => (ζ i).eval 0) := by
  intro i j he
  apply h.inj
  exact ((h.points i).zero.symm.trans he).trans (h.points j).zero

theorem outer (h : Family P Q J ξ ζ μ) {i : Fin 4} (hi : i ≠ 0) : ξ i ≠ 0 :=
  fun he => hi (h.inj (he.trans h.origin.symm))

end Family

end J2.FourClusters
