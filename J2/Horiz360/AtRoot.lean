module

public import J2.Horiz360.Strict
public import J2.Fourteen23.Quiet
public import J2.RationalMinors.Shift

/-! # The initial three moments on the fourteenfold column -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors Fourteen23

structure Frame (P Q B : Plane K) (f : K[X]) (J : K) (M : ℕ → K[X]) : Prop where
  branch : Fourteen23.Local P Q f J
  table : Minors.Table P Q B 40 256 1 M
  bound : Delay M

namespace Frame
variable (h : Frame P Q B f J M)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem heavy : Fourteen23.Heavy P Q f J 0 :=
  ⟨h.branch.full,h.branch.root,h.branch.other⟩

theorem value (hj : j ≤ 2) (hi : i ≤ 14) :
    Value P (y K^j*Q) 28 256 i ((M j).coeff i) := by
  obtain ⟨Z,hw,he⟩ := h.table j hj
  have hp := h.branch.full
  have hb := hw.border_of_degree (by decide) (hp.monic.pow 2)
    (by rw [natDegree_pow,hp.degree]) one_ne_zero (by rw [map_one,one_mul,hp.first])
  have hh : (border B).rootMultiplicity 0 = 28 := by
    rw [hb,order_pow hp.monic.ne_zero,h.branch.root]
  have hv := hw.select_power hh (by decide) (by decide) (by omega : i+2*(2*10) < 256)
    (hp.source.multiple _) (by
      intro t ht _
      rw [hb,order_pow hp.monic.ne_zero]
      have := h.branch.other t ht
      interval_cases f.rootMultiplicity t <;> constructor <;> omega)
  rw [← he,slice_coeff]
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hv

theorem product (j : ℕ) : zoom 2 3 (y K^j*Q) = x K^(2*j+84)*(vertical (X^j)*angQ Q) := by
  have he := zoom_eq (m := 84) h.branch.tied.second
  change zoom 2 3 Q = x K^84*angQ Q at he
  rw [map_mul,map_pow,map_pow,vertical_X,he,pow_add,pow_mul]
  rw [show zoom 2 3 (y K) = x K^2*y K by simp [zoom],mul_pow]
  ring

theorem early (hj : j ≤ 2) : X^(10+j) ∣ M j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_contra hn
  have := (h.value hj (by omega)).zoom_min hn (by decide) (by decide : 0 < 2)
    (by decide : 0 < 3) h.branch.tied.first (Dvd.intro _ (h.product j).symm) (by omega)
  omega

theorem next (hj : j ≤ 2) :
    AtIndex (angP P) (vertical (X^j)*angQ Q) 28 3 j ((M j).coeff (10+j)) :=
  (h.value hj (by omega)).zoom_to (M := 3) (by decide) (by decide : 0 < 2)
    (by decide : 0 < 3) h.branch.tied.first (h.product j) (by omega) (by omega)

theorem base : (M 0).coeff 10 ≠ 0 := by
  intro hz
  apply h.heavy.probe (G := 1) (w := 0) (n := 5) (i := 10) _ (by decide) (by decide) rfl rfl
  · obtain ⟨W,hw,he⟩ := h.table 0 (by decide)
    rw [pow_zero] at hw
    exact ⟨_,W,hw,by rwa [← he,slice_coeff] at hz⟩
  rw [map_one]
  have hy := MomentLead.y K 2 3
  simpa using (show MomentLead 2 3 (0*1) (y K^0) from
    ⟨hy.1.inward_power 0,by rw [hy.1.initial_power,hy.2,pow_zero,zero_mul,pow_zero]⟩)

end Frame

end J2.Horiz360
