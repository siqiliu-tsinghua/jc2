module

public import J2.LightEight.Short
public import J2.DoubleSeven.Unique

/-! # The mixed second moment identifies the two angular marks -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
open Good IsLocalRing DoubleSeven.Extra

theorem Table.at_ends (o : Table w b t E F G H) :
    (1-w)^2*G.eval 1-(-w)^2*G.eval 0 = 0 := by
  have hv := o.moment 2 3 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [residue_one] at hv
  simpa [combine,probeJet,Four.power,Four.mul,Four.get,leftJet,rightJet,corrected,
    span,sq] using hv

variable {B : ValuationSubring K} [CharP (ResidueField B) 5189] {i₀ i₁ : Fin 5}
local instance : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩

theorem same_index (h : Chosen B i₀ p ν x y) (g : Chosen B i₁ q μ x z) : i₀ = i₁ := by
  let φ := ZMod.castHom (dvd_refl 5189) (ResidueField B)
  have hn : ∀ i j : Fin 5, ((seed i).r : Fp) = (seed j).r → i = j := by decide +kernel
  apply hn i₀ i₁
  apply φ.injective
  simpa only [map_natCast] using h.first.unique g.first

structure Agree (w b t : K) (E F G H : K[X]) (x y : K) : Prop extends Table w b t E F G H where
  left : w-1 ≠ 0
  right : w ≠ 0
  second₀ : G.eval 0 = (w-1)^2*x
  second₁ : G.eval 1 = w^2*x
  third₀ : H.eval 0 = (w-1)^3*y
  third₁ : H.eval 1 = w^3*y
  cubic : w^3 = -(w-1)^3

theorem Agree.split (o : Agree w b t E F G H x y) :
    gap w = 0 ∨ prod w = -1 := by
  rw [← add_eq_zero_iff_eq_neg,← mul_eq_zero]
  unfold gap prod
  linear_combination o.cubic

theorem Agree.ne (o : Agree w b t E F G H x y) : prod w ≠ 0 := mul_ne_zero o.right o.left

variable [CharZero K]

omit [CharZero K] in
private theorem read_site (h : Endpoint (C β*F) (C β^2*G) (C β^3*H) α J ε z d p ν x y)
    (hn : β ≠ 0) (hf : F.eval z = a) :
    d = β*a ∧ a ≠ 0 ∧ G.eval z = a^2*x ∧ H.eval z = a^3*y := by
  have he := h.first.symm
  rw [eval_mul,eval_C,hf] at he
  refine ⟨he,fun hz => h.unit (by rw [he,hz,mul_zero]),?_,?_⟩
  · have hh := h.second
    rw [he,eval_mul,eval_pow,eval_C,mul_pow,mul_assoc] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ hn) hh
  · have hh := h.third
    rw [he,eval_mul,eval_pow,eval_C,mul_pow,mul_assoc] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ hn) hh

theorem agree (o : Table w b t E F G H) (hn : β ≠ 0)
    (h₀ : Endpoint (C β*F) (C β^2*G) (C β^3*H) α J (-1) 0 d₀ p ν x y)
    (h₁ : Endpoint (C β*F) (C β^2*G) (C β^3*H) α J 1 1 d₁ q μ s z)
    (g : Chosen B i₀ p ν x y) (f : Chosen B i₁ q μ s z) (ha : α ≠ 0) :
    d₀ = β*(w-1) ∧ d₁ = β*w ∧ p = q ∧ ν = μ ∧ x = s ∧ y = z ∧
      Agree w b t E F G H x y := by
  obtain ⟨hl,hc,u₀,v₀⟩ := read_site h₀ hn o.zero
  obtain ⟨hr,hd,u₁,v₁⟩ := read_site h₁ hn o.one
  have he : x = s := by
    have hh := o.at_ends
    rw [u₀,u₁] at hh
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd))
    linear_combination -hh
  subst s
  obtain rfl := same_index g f
  obtain ⟨rfl,rfl,_,rfl⟩ := g.unique f
  refine ⟨hl,hr,rfl,rfl,rfl,rfl,o,hc,hd,u₀,u₁,v₀,v₁,?_⟩
  have hi := g.invariant.ne (matched i₀).2.2.1
  have hv : ν ≠ 0 := fun e => hi (by rw [e,zero_div])
  have ht := h₀.ratio h₁ ha
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ h₀.unit),hl,hr] at ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) (mul_ne_zero hv (pow_ne_zero 5 h₀.pn)))
  linear_combination ht

end J2.LightEight
