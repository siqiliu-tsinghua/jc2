module

public import J2.TwoFiftyFive.Nine.Action
public import J2.TwoFiftyFive.Nine.Quotient
public import J2.TwoFiftyFive.Nine.Variation

/-! # Reducing the entire sheet to a five-coefficient obstruction on one pure corner -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {P Q W : Plane K} {J B L : K}
    {g l p q H Z : Polynomial K} {i j n : ℕ}
variable {b c v z t : K} {u r : Polynomial K}

theorem action_coeff (hu : X^10 ∣ r-C c*X^5-act 1 b v z t u)
    (hi : 5 ≤ i) (hi' : i < 9) :
    r.coeff (i+1) = (b+6*v-(i+1:K)*v)*u.coeff (i+1)+(t-i*z)*u.coeff i := by
  have he := X_pow_dvd_iff.mp hu (i+1) (by omega)
  rw [coeff_sub,coeff_sub,coeff_C_mul_X_pow,ite_eq_right (by omega),sub_zero,
    sub_eq_zero] at he
  rw [he,act,Nat.cast_one,one_mul,coeff_sub,add_mul,add_mul,add_mul,
    coeff_add,coeff_add,coeff_add,mul_assoc (C t),mul_assoc (C z),mul_assoc 6,
    coeff_C_mul,coeff_ofNat_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_mul,coeff_X_mul,GD.radial_coeff,GD.radial_coeff,Nat.cast_add_one]
  ring

theorem Layers.variation_law [CharZero K] (h : Layers B L g l p q)
    (h₀ : X^10 ∣ l-g*u) (h₁ : X^10 ∣ q-(p*u+g*r)) :
    ∃ b v z : K, B*(4*b+7*v) = 6 ∧
      Variation b v z (u.coeff 5) (u.coeff 6) (u.coeff 7) (u.coeff 8) (u.coeff 9)
        (r.coeff 6) (r.coeff 7) (r.coeff 8) (r.coeff 9) := by
  obtain ⟨b,v,z,t,c,hb,ht,hp,hq⟩ := h.parameters
  have hd := quotient_action h.unit h₀ h₁ hp hq
  have he := action_coeff hd (i := 5) le_rfl (by decide)
  have hf := action_coeff hd (i := 6) (by decide) (by decide)
  have hg := action_coeff hd (i := 7) (by decide) (by decide)
  have hh := action_coeff hd (i := 8) (by decide) (by decide)
  norm_num at he hf hg hh
  refine ⟨b,v,z,hb,?_,?_,?_,?_⟩
  · rw [he]; linear_combination u.coeff 5*ht
  · rw [hf]; linear_combination u.coeff 6*ht
  · rw [hg]; linear_combination u.coeff 7*ht
  rw [hh]; linear_combination u.coeff 8*ht

def test {R : Type*} [CommRing R] (u : Polynomial R) := u.coeff 6*Moment.hankel (u.coeff 6) (u.coeff 7) (u.coeff 8)*
    obstruction (u.coeff 5) (u.coeff 6) (u.coeff 7) (u.coeff 8) (u.coeff 9)

structure Terminal (g l u : Polynomial K) (L : K) : Prop where
  source : L ≠ 0
  unit : g.coeff 0 ≠ 0
  unit' : l.coeff 0 ≠ 0
  first : g.natDegree ≤ 9
  second : l.natDegree ≤ 13
  initial : bracket g l = C L*X^21
  quotient : X^10 ∣ l-g*u
  vanish : test u = 0

theorem terminal [CharZero K] (h : Layers B L g l p q) (hl : l.coeff 0 ≠ 0)
    (h₀ : X^10 ∣ l-g*u) (h₁ : X^10 ∣ q-(p*u+g*r))
    (hs : u.coeff 6 ≠ 0 → Signature B (u.coeff 6) (u.coeff 7) (u.coeff 8) (u.coeff 9)
      (r.coeff 6) (r.coeff 7) (r.coeff 8) (r.coeff 9)) : Terminal g l u L := by
  refine ⟨h.source,h.unit,hl,h.first,h.second,h.initial,h₀,?_⟩
  unfold test
  obtain ⟨b,v,z,hb,hv⟩ := h.variation_law h₀ h₁
  by_cases hn : u.coeff 6*Moment.hankel (u.coeff 6) (u.coeff 7) (u.coeff 8) = 0
  · rw [hn,zero_mul]
  obtain ⟨ha,hh⟩ := mul_ne_zero_iff.mp hn
  rw [(hs ha).obstruction hv hb ha hh,mul_zero]

open TwoTen.Ten (cross)

theorem OrbitData.terminal [CharZero K] [IsAlgClosed K] {T U : Plane K}
    {f D : Polynomial K} {a : K} (h : OrbitData P Q f a J)
    (ht : ExchangeRows 2 P T a D) (hu : ExchangeRows 3 Q U a D)
    (hj : localJac 4 6 T U = MvPolynomial.C (J/2)*x K^9*vertical D)
    (hl : ∀ W, Bound (axis 0) W 9 →
      x K^10 ∣ Nine.pole (a^2)^9*cross 15 U-cross 10 T*W → Limits W) :
    ∃ A F V : Polynomial K, ∃ L : K, Terminal A F V L := by
  obtain ⟨W,hz,hw⟩ := h.clear ht hu (j := 3) (by decide)
  have hh := hl W hz hw
  obtain ⟨hb,h₀,h₁⟩ := h.quotient ht hu hw hz
  have hl' := focus_unit hu.reflected (hu.starts h.second h.monic h.plus)
  refine ⟨_,_,_,_,Nine.terminal (h.layers ht hu hj) hl' h₀ h₁ ?_⟩
  rw [← coeffX_zero,read_focus hb (by decide),read_focus hb (by decide),
    read_focus hb (by decide),read_focus hb (by decide),read_focus hb (by decide),
    read_focus hb (by decide),read_focus hb (by decide),read_focus hb (by decide)]
  exact h.signature ht hu hw hh

theorem Sheet.terminal [CharZero K] [IsAlgClosed K] {R : Plane K} {f : Polynomial K} {a : K}
    (h : Sheet P Q R f g a J) : ∃ A F V : Polynomial K, ∃ L : K, Terminal A F V L := by
  obtain ⟨D,T,U,ht,hu,hj⟩ := h.exchange
  refine h.orbitData.terminal ht.core hu.core hj ?_
  intro W hz hw
  have hx := ht.core.unit h.first h.monic h.degree
  change (slice (cross 10 T) 24).eval 0 = 1 at hx
  have hh : Bound (axis 1) (Nine.pole (a^2)^9*cross 15 U) (24+21) :=
    ((pole_bound _).pow _).mul (cross_bound hu.box.left 15)
  have hy : Bound (axis 1) W 21 := by
    refine Moment.jet_quotient (u := 24) (d := 9) (cross_bound ht.box.left 10) hh ?_ hz hw
    rw [slice_border] at hx
    intro he
    have hd := congrArg (fun p : Polynomial K => p.coeff 24) he
    rw [border_coeff,coeff_face,ite_eq_left (by norm_num [wt_axis]),coeff_zero] at hd
    exact zero_ne_one (hd.symm.trans (by rwa [border_coeff] at hx))
  exact limits ht.box hu.box hj hx ⟨hz,hy⟩ hw

end J2.TwoFiftyFive.Nine
