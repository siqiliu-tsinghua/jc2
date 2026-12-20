module

public import J2.Seven360.Cubic.Base
public import J2.Residue.RamifiedGap

/-! # The three-step gap above the isolated sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Seven
open Polynomial Poles Residue Seven360.Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V : Plane K} {a J : K} {f : K[X]} {i j k : ℕ}

open scoped Classical

structure SideChart (P Q U V : Plane K) (f : K[X]) (J : K) : Prop where
  first : Level (dir 1 11) P 54
  second : Level (dir 1 11) Q 90
  source : Source Q P 210 126 7
  degree : (border Q).natDegree = 90
  root : (border Q).rootMultiplicity 0 = 60
  other : ∀ t, t ≠ 0 → (border Q).rootMultiplicity t ≤ 15
  left : Bound (inward 3 1) P (-↑(108:ℕ))
  right : Bound (inward 3 1) Q (-↑(180:ℕ))
  from_left : Cluster.focus 3 1 36 P = ramify 2 U
  from_right : Cluster.focus 3 1 60 Q = ramify 2 V
  inner : Face 3 5 3 2 12 U V f J
  roots : Simple f

namespace SideChart
variable (h : SideChart P Q U V f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem zoom (j : ℕ) :
    Residue.zoom 3 1 (y K^j*P^2) = x K^(3*j+216)*ramify 2 (y K^j*U^2) := by
  have hz : Residue.zoom 3 1 P = x K^108*ramify 2 U := by
    rw [← h.from_left,Cluster.focus,zoom_eq h.left]
    rfl
  have hy : Residue.zoom 3 1 (y K) = x K^3*y K := by simp [Residue.zoom]
  rw [map_mul,map_pow,map_pow,hz,hy,mul_pow,mul_pow,← pow_mul,← pow_mul,
    mul_mul_mul_comm,← pow_add,map_mul,map_pow,map_pow,ramify_y]

theorem isolate (hi : i < 56) (hv : AtIndex Q (y K^j*P^2) 90 1200 i a) :
    Value Q (y K^j*P^2) 60 1200 i a := by
  obtain ⟨B,R,hB,rfl⟩ := hv
  have hj : PowerSource Q (y K^j*P^2) 210 252 7 := ⟨P,126,2,dvd_mul_left _ _,rfl,h.source⟩
  have hn : (border Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun he => by have := h.degree; simp [he] at this)
  have hb := hB.border_of_degree (by decide) (GD.unit_monic (leadingCoeff_ne_zero.mp hn))
    ((GD.unit_degree (leadingCoeff_ne_zero.mp hn)).trans h.degree) hn
    (by rw [GD.unitLeading,mul_comm (border Q),← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul])
  have hr (t : K) : (border B).rootMultiplicity t = (border Q).rootMultiplicity t := by
    rw [hb,GD.unit_order (leadingCoeff_ne_zero.mp hn)]
  have ht := hB.select_power ((hr 0).trans h.root) (by omega) (by omega)
    (i := i) (by omega) hj (by
      intro t ht hm
      rw [hr] at hm ⊢
      have := h.other t ht
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_right (by omega : (7:ℤ) ≤ 7) (Int.natCast_nonneg _)) (by omega)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : (210:ℤ)+i-252 ≤ 13)
        (Int.natCast_nonneg _)) (by omega))
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using ht

theorem lift (hi : i < 56) (_hj : j ≤ 2)
    (hv : AtIndex Q (y K^j*P^2) 90 1200 i a) (he : k+(3*j+39) = i) :
    AtIndex (ramify 2 V) (ramify 2 (y K^j*U^2)) 60 (2*300) k a := by
  rw [← h.from_right]
  exact (h.isolate hi hv).zoom_to (a := 3) (b := 1) (by omega) (by decide) (by decide) h.right
    (h.zoom j) (by omega) (by omega)

theorem before (hi : i ≤ 46+3*j) (hj : j ≤ 2)
    (hv : AtIndex Q (y K^j*P^2) 90 1200 i a) : a = 0 := by
  by_contra hn
  have hh := (h.isolate (by omega) hv).zoom_min (a := 3) (b := 1) hn (by omega)
    (by decide) (by decide) h.right
    (show x K^(3*j+216) ∣ _ from ⟨_,h.zoom j⟩) (by omega)
  have ht := h.lift (by omega) hj hv (k := i-(3*j+39)) (by omega)
  refine hn (ht.below (by omega) (by omega) (k := 4) (by decide) (by omega)
    (by rw [h.inner.second]; exact h.inner.monic.pow _) (by rw [h.inner.second,natDegree_pow,h.inner.degree])
    fun B R hR l hl => early h.inner h.roots (by omega) hl ⟨B,R,hR,rfl⟩)

end SideChart

theorem SideChart.low (h : SideChart P Q U V f J) : Seven360.Cubic.Low U V 12 2 := by
  intro j hj
  have ht : AtIndex Q (vertical (X^j)*P^2) 90 1200 (2*4+(3*j+39)) 0 := by
    refine MomentOrder.power_top (γ := 11) h.source (by omega) h.second h.first h.degree
      (by decide) (by decide) (E' := 780) (F' := 468) (by decide) (by decide) (by decide)
      (natDegree_X_pow _) (monic_X_pow _) (by omega) ?_
    intro q hq i hi
    refine ⟨X^q,monic_X_pow _,natDegree_X_pow _,fun w hw => ?_⟩
    rw [map_pow,vertical_X] at hw
    exact h.before (by omega) (by omega) hw
  rw [map_pow,vertical_X] at ht
  have hv := h.lift (k := 2*4) (by omega) hj ht rfl
  obtain ⟨B,R,hR,_,he⟩ := hv.unramify (by omega) (by omega) (by decide)
    (by rw [h.inner.second]; exact h.inner.monic.pow _) (by rw [h.inner.second,natDegree_pow,h.inner.degree])
  exact ⟨B,R,hR,he⟩

end J2.ThreeNinetyOne.Seven
