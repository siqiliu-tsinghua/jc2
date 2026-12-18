module

public import J2.Orbit363.Quint

/-! # Factoring the orbit polynomial at the double and quintuple positions -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}

structure Mixed (f A : K[X]) (z t u : K) : Prop extends Quint f A z where
  tn : t ≠ 0
  un : u ≠ 0
  tx : t^4 ≠ z^4
  zu : z^4 ≠ u
  tu : t^4 ≠ u
  pair : A.rootMultiplicity (t^4) = 2
  shape : A = (X-C (z^4))^5*((X-C (t^4))^2*(X-C u))

variable [CharZero K]

theorem Quint.mixed (h : Quint f A z) (ht : f.rootMultiplicity t = 2) :
    ∃ u : K, Mixed f A z t u := by
  have hn : t ≠ 0 := by intro he; rw [he,h.orbit.order_zero] at ht; contradiction
  rw [h.orbit.order hn] at ht
  have hx : t^4 ≠ z^4 := fun e => by rw [e,h.heavy] at ht; contradiction
  obtain ⟨B,hB,hb⟩ := order_factor h.monic.ne_zero (z^4)
  rw [h.heavy] at hB
  have hm := (monic_X_sub_C (z^4)).pow 5
  have bm := hm.of_mul_monic_left (show (_*B).Monic by rw [← hB]; exact h.monic)
  have ht' : B.rootMultiplicity (t^4) = 2 := by
    rw [hB,rootMultiplicity_mul (mul_ne_zero hm.ne_zero bm.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hx]),zero_add] at ht
    exact ht
  obtain ⟨T,hT,h₀⟩ := order_factor bm.ne_zero (t^4)
  rw [ht'] at hT
  have hh := (monic_X_sub_C (t^4)).pow 2
  have tm := hh.of_mul_monic_left (show (_*T).Monic by rw [← hT]; exact bm)
  have hd := h.degree
  rw [hB,hm.natDegree_mul bm,hT,hh.natDegree_mul tm,natDegree_pow,natDegree_pow,
    natDegree_X_sub_C,natDegree_X_sub_C] at hd
  let u := -T.coeff 0
  have he : T = X-C u := by unfold u; rw [map_neg,sub_neg_eq_add]; exact tm.eq_X_add_C (by omega)
  rw [he] at hT h₀
  rw [hT] at hb hB
  exact ⟨u,h,hn,fun e => h.orbit.nz (by simp [hB,e]),hx,
    fun e => hb (by simp [e]),fun e => h₀ (by simp [e]),ht,hB⟩

namespace Mixed
variable (h : Mixed f A z t u)
include h

theorem light (hx : a^4 ≠ z^4) (hy : a^4 ≠ t^4) : f.rootMultiplicity a ≤ 1 := by
  by_cases hh : a = 0
  · rw [hh,h.orbit.order_zero]
  have hn := mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero (t^4))) (X_sub_C_ne_zero u)
  rw [h.orbit.order hh,h.shape,rootMultiplicity_mul (mul_ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _)) hn),
    rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hx]),
    rootMultiplicity_mul hn,rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr hy]),
    zero_add,zero_add]
  exact (order_le_degree _ _).trans_eq (natDegree_X_sub_C _)

theorem order₂ (hx : a^4 = t^4) : f.rootMultiplicity a = 2 := by
  have hn : a ≠ 0 := by rintro rfl; exact pow_ne_zero 4 h.tn (hx.symm.trans (by simp))
  rw [h.orbit.order hn,hx,h.pair]

omit [CharZero K] in
theorem split : f = X*((X^4-C (z^4))^5*((X^4-C (t^4))^2*(X^4-C u))) := by
  rw [h.orbit.split,h.shape]
  simp only [pow_one,map_mul,map_pow,map_sub,expand_C,expand_X]

end Mixed

end J2.Orbit363
