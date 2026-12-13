module

public import J2.Path.Crossing

/-! # A single horizontal polynomial for all choices of centre -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite

variable {K : Type*} [Field K] [CharZero K] {P Q T H : Plane K} {z t : K}
  {r s A b M B u v D c k : ℕ}

/-- The common base of the top horizontal row, before any translation. -/
structure Horizontal (P Q T : Plane K) (r s A b : ℕ) : Prop extends Normal P Q r s A b where
  nz : T ≠ 0
  homogeneous : IsWeightedHomogeneous (axis 1) T b
  degree : (row T).natDegree = A
  clock : ∃ S, Clock 1 b (row T) S 1
  powers : ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
    stripe P (r*b) = C α*T^r ∧ stripe Q (s*b) = C β*T^s

theorem Normal.horizontal_data (h : Normal P Q r s A b) :
    ∃ T, Horizontal P Q T r s A b := by
  obtain ⟨T,α,β,hn,hw,⟨U,hu,hj⟩,hd,ha,hb,he,hf⟩ := h.mother
  have huh : IsWeightedHomogeneous (axis 1) U 1 := by simpa [axis] using hu
  exact ⟨T,h,hn,hw,hd,⟨row U,by decide,h.pos,row_ne hw hn,one_ne_zero,
    by simpa using row_eigen hw huh hj⟩,α,β,ha,hb,he,hf⟩

namespace Horizontal

omit [CharZero K] in
theorem ne (h : Horizontal P Q T r s A b) : row T ≠ 0 := row_ne h.homogeneous h.nz

theorem translate_power (h : Horizontal P Q T r s A b) (t : K) :
    ∃ α : K, α ≠ 0 ∧ stripe (translateX t P) (r*b) = C α*(translateX t T)^r := by
  obtain ⟨α,_,ha,_,he,_⟩ := h.powers
  refine ⟨α,ha,?_⟩
  rw [stripe_translate (h.minimal.horizontal h.left).bound,he,map_mul,map_pow,
    show translateX t (C α) = C α from subst_C _ _ _]

theorem bottom (h : Horizontal P Q T r s A b) (t : K) :
    Top (-axis 0) (stripe (translateX t P) (r*b))
      (-(↑(r*(row T).rootMultiplicity t:ℕ))) := by
  obtain ⟨α,ha,he⟩ := h.translate_power t
  rw [he,Nat.cast_mul,← mul_neg]
  exact ((translateX_bottom t h.homogeneous h.nz).pow r).C_mul ha

theorem at_heavy (h : Horizontal P Q T r s A b) (ht : b < (row T).rootMultiplicity t) :
    Centered (translateX t P) (translateX t Q) r s A b ((row T).rootMultiplicity t) := by
  obtain ⟨_,β,_,hb,_,hf⟩ := h.powers
  refine ⟨h.translate t,ht,h.bottom t,?_⟩
  rw [stripe_translate (h.minimal.horizontal_right h.right).bound,hf,map_mul,map_pow,
    show translateX t (C β) = C β from subst_C _ _ _,Nat.cast_mul,← mul_neg]
  exact ((translateX_bottom t h.homogeneous h.nz).pow s).C_mul hb

variable [IsAlgClosed K]

theorem at_light (h : Horizontal P Q T r s A b) (ht : (row T).rootMultiplicity t < b) :
    Sieve.lowerOK ((row T).rootMultiplicity t) b = true := by
  by_cases hp : 0 < (row T).rootMultiplicity t
  · have n := h.translate t
    obtain ⟨_,_,he⟩ := first_slope n.minimal n.data.left_pos hp
      (n.minimal.horizontal n.left) (h.bottom t)
    exact he.lowerOK n.minimal n.data ht
  rw [Nat.eq_zero_of_not_pos hp]
  exact Sieve.incoming_zero h.pos _ _ _

theorem step (h : Horizontal P Q T r s A b)
    (hb : Branch (translateX t P) (translateX t Q) H z (A+b) r s M B u v D c k)
    (i : ℕ) (hi : i ∈ masses (row T)) : D ∣ c*i := by
  obtain ⟨a,_,rfl⟩ := (masses_mem _).mp hi
  obtain ⟨α,ha,he⟩ := h.translate_power t
  have ht := h.translate t
  have hn : row (translateX t T) ≠ 0 :=
    row_ne (translateX_hom t h.homogeneous) ((map_ne_zero_iff _ (translateX_auto t).1).mpr h.nz)
  have hh := hb.step_root (ht.minimal.horizontal ht.left) ha he hn (a-t)
  rwa [row_translate,order_comp h.ne (by simp),Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,sub_add_cancel] at hh

theorem heavy (h : Horizontal P Q T r s A b) :
    ∃ t : K, b < (row T).rootMultiplicity t := by
  obtain ⟨_,he⟩ := h.clock
  simpa only [one_mul] using he.heavy (by rw [one_mul,h.degree]; exact h.gt)

end Horizontal
end J2
