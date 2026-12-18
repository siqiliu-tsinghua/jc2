module

public import J2.Seven360.Cubic.Base
public import J2.Residue.RamifiedGap

/-! # The order-four window below the two parent triples -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


structure SideChart (P Q U V : Plane K) (f : K[X]) (J : K) (b v c γ d : ℕ) : Prop where
  form : b = 12 ∧ v = 2 ∧ c = 5 ∧ γ = 9 ∧ d = 2 ∨
    b = 15 ∧ v = 1 ∧ c = 3 ∧ γ = 5 ∧ d = 3
  first : Level (dir 1 γ) P 54
  second : Level (dir 1 γ) Q 90
  source : Source Q P 90 54 c
  degree : (border Q).natDegree = 90
  root : (border Q).rootMultiplicity 0 = 5*b
  other : ∀ t, t ≠ 0 → (border Q).rootMultiplicity t ≤ 15
  left : Bound (inward 1 1) P (-↑(3*b:ℕ))
  right : Bound (inward 1 1) Q (-↑(5*b:ℕ))
  from_left : Cluster.focus 1 1 (3*b) P = ramify v U
  from_right : Cluster.focus 1 1 (5*b) Q = ramify v V
  inner : Face 3 5 3 2 b U V f J
  roots : Simple f

namespace SideChart
variable (h : SideChart P Q U V f J b v c γ d)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem zoom (j : ℕ) :
    Residue.zoom 1 1 (y K^j*P^2) = x K^(j+6*b)*ramify v (y K^j*U^2) := by
  have hz : Residue.zoom 1 1 P = x K^(3*b)*ramify v U := by
    rw [← h.from_left,Cluster.focus,Nat.cast_one,one_mul,zoom_eq h.left]
    rfl
  have hy : Residue.zoom 1 1 (y K) = x K*y K := by simp [Residue.zoom]
  rw [map_mul,map_pow,map_pow,hz,hy,mul_pow,mul_pow,← pow_mul,
    mul_mul_mul_comm,← pow_add,show 3*b*2 = 6*b by ring,map_mul,map_pow,map_pow,ramify_y]

theorem isolate (hi : i < 24) (hv : AtIndex Q (y K^j*P^2) 90 900 i a) :
    Value Q (y K^j*P^2) (5*b) 900 i a := by
  obtain ⟨B,R,hB,rfl⟩ := hv
  have hs := h.form
  have hj : PowerSource Q (y K^j*P^2) 90 108 c := ⟨P,54,2,dvd_mul_left _ _,rfl,h.source⟩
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
      · exact le_trans (mul_le_mul_of_nonneg_right (by omega : (c:ℤ) ≤ 5) (Int.natCast_nonneg _)) (by omega)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : (90:ℤ)+i-108 ≤ 5)
        (Int.natCast_nonneg _)) (by omega))
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using ht

theorem lift (hi : i < 24) (_hj : j ≤ d)
    (hv : AtIndex Q (y K^j*P^2) 90 900 i a) (he : k+(j+b+1) = i) :
    AtIndex (ramify v V) (ramify v (y K^j*U^2)) (5*b) (v*300) k a := by
  have hs := h.form
  rw [← h.from_right]
  exact (h.isolate hi hv).zoom_to (by omega) (by decide) (by decide) (by simpa using h.right)
    (h.zoom j) (by omega) (by omega)

theorem before (hi : i ≤ 19+j) (hj : j ≤ d)
    (hv : AtIndex Q (y K^j*P^2) 90 900 i a) : a = 0 := by
  have hs := h.form
  by_contra hn
  have hh := (h.isolate (by omega) hv).zoom_min hn (by omega)
    (by decide) (by decide) (by simpa using h.right)
    (show x K^(j+6*b) ∣ _ from ⟨_,h.zoom j⟩) (by omega)
  have ht := h.lift (by omega) hj hv (k := i-(j+b+1)) (by omega)
  refine hn (ht.below (by omega) (by omega) (k := 4) (by decide) (by omega)
    (by rw [h.inner.second]; exact h.inner.monic.pow _) (by rw [h.inner.second,natDegree_pow,h.inner.degree])
    fun B R hR l hl => early h.inner h.roots (by omega) hl ⟨B,R,hR,rfl⟩)

end SideChart

theorem SideChart.low (h : SideChart P Q U V f J b v c γ d) : Low U V b d := by
  intro j hj
  have hs := h.form
  have ht : AtIndex Q (vertical (X^j)*P^2) 90 900 (v*4+(j+b+1)) 0 := by
    refine MomentOrder.power_top h.source (by omega) h.second h.first h.degree
      (by decide) (by omega) (E' := 90*γ-90) (F' := 54*γ-54) (by omega) (by omega) (by omega)
      (natDegree_X_pow _) (monic_X_pow _) (by omega) ?_
    intro q hq i hi
    refine ⟨X^q,monic_X_pow _,natDegree_X_pow _,fun w hw => ?_⟩
    rw [map_pow,vertical_X] at hw
    exact h.before (by omega) (by omega) hw
  rw [map_pow,vertical_X] at ht
  have hv := h.lift (k := v*4) (by omega) hj ht rfl
  obtain ⟨B,R,hR,_,he⟩ := hv.unramify (by omega) (by omega) (by decide)
    (by rw [h.inner.second]; exact h.inner.monic.pow _) (by rw [h.inner.second,natDegree_pow,h.inner.degree])
  exact ⟨B,R,hR,he⟩

end Cubic

end J2.Seven360
