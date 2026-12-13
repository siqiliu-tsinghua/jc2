module

public import J2.Sixfold.Last.Prepare

/-! # Regularity in the reciprocal coordinate -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Last
open MvPolynomial TwoRoots Cover OneForty Residue

variable {K : Type*} [Field K] {P U V L : Plane K} {a t u c d r : K} {e : ℕ}

namespace Test

variable {k : ℕ}

abbrev axisT (U : Plane K) := (embed K (x K)^2)⁻¹*embed K U
abbrev axisZ (L : Plane K) (t : K) := embed K (x K)^2*embed K L-base K t

theorem out_eval (h : Test k a t u c d r U V L) (hp : Cyclic P 2 e) (hr : RegularAt P e c d) :
    ∃ S : Plane K, atPair (base K) (axisZ L t) (axisT U) (change a t u (back 2 e P)) = embed K S := by
  obtain ⟨S,hS⟩ := h.cover hr
  have hx := sx_ne K
  have hs : embed K (x K)^3*embed K L ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx) ((map_ne_zero_iff _ (inj K)).mpr h.ln)
  have hw : axisZ L t + base K t = (embed K (x K)^3*embed K L)/embed K (x K) := by
    rw [axisZ,sub_add_cancel]
    field_simp
  have hh : axisT U + base K (β a u) + base K (a^2)⁻¹ * axisZ L t^2 =
      (embed K (x K)^2)⁻¹ := by
    have he := congrArg (embed K) h.height
    simp only [map_add,map_mul,map_pow,map_sub,map_one] at he
    simp only [axisT,axisZ,base,RingHom.comp_apply]
    field_simp
    simp only [one_div]
    linear_combination he
  refine ⟨S,?_⟩
  rw [change,at_subst,map_add,at_x,at_C,offset,map_add,map_add,at_y,at_C,map_mul,
    at_C,map_pow,at_x,hw,hh,hp.back_at _ hx hs]
  have he := congrArg (embed K) hS
  rw [map_subst,map_mul,map_pow,map_mul,map_pow] at he
  rw [show base K = (embed K).comp C from rfl,he,inv_mul_cancel_left₀ (pow_ne_zero _ hx)]

theorem argument (h : Test 3 a t u c d r U V L) :
    ((axisT U)^5)⁻¹ *
    atPair (base K) (axisT U) ((embed K (x K)^4)⁻¹*embed K V)
      (drift t c (tail a t u c d)) = axisZ L t := by
  have hu := (map_ne_zero_iff _ (inj K)).mpr h.un
  have hx := sx_ne K
  have hw := congrArg (embed K) h.width
  simp only [map_mul,map_pow,map_sub] at hw
  simp only [drift,map_add,map_sub,map_mul,map_pow,at_x,at_y,at_C,axisT,axisZ,base,RingHom.comp_apply]
  field_simp
  linear_combination embed K (x K)^2 * hw

theorem upper (h : Test 3 a t u c d r U V L) (hp : Side P e a c d) (hd : Double (out a t u e P) e) :
    Bound (dir 1 2) (moved t c (tail a t u c d) e (out a t u e P)) (↑(e*4:ℕ)) := by
  obtain ⟨S,hS⟩ := h.out_eval hp.cover hp.reg
  change atPair (base K) (axisZ L t) (axisT U) (out a t u e P) = embed K S at hS
  have hu : axisT U ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ (sx_ne K)))
    ((map_ne_zero_iff _ (inj K)).mpr h.un)
  have hh : readAt (dir 2 4) (moved t c (tail a t u c d) e (out a t u e P)) U V =
      embed K (x K)^(-(↑(e*8:ℕ):ℤ))*embed K (U^(e*4)*S) := by
    rw [readAt,dir_zero,dir_one,zpow_neg,zpow_neg,show (2:ℤ) = ↑(2:ℕ) by rfl,
      show (4:ℤ) = ↑(4:ℕ) by rfl,zpow_natCast,zpow_natCast,moved,at_subst,at_x,
      at_flip hd _ hu,h.argument,hS,map_mul,map_pow,zpow_neg,zpow_natCast,axisT,mul_pow,
      inv_pow,← pow_mul,show 2*(e*4) = e*8 by omega,mul_assoc]
  have hb := probe_bound (by decide : dir 2 4 0 ≠ 0) (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    (by rw [h.unit,map_one]) (by rw [h.linear,map_one,one_mul]) hh
  intro m hm
  have ht := hb _ hm
  rw [wt_dir] at ht ⊢
  omega

end Test
end J2.Sixfold.Last
