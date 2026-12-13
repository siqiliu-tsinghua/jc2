module

public import J2.OneThirtyTwo.Orbit

/-! # The two cubic orbits cannot cancel, even with independent sign choices -/

@[expose] public section
noncomputable section
namespace J2.OneThirtyTwo
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {u v a b J x₁ x₂ j l : K}
  {P Q B W : Plane K}

theorem nine (hu : u ≠ 0) (he : (u+v)^2 = 6*u*v) (hh : v^2+9*u^2 = 0) : False := by
  have ht : 2*u+v = 0 := by
    apply mul_left_cancel₀ hu
    linear_combination (1/4)*hh - (1/4)*he
  apply pow_ne_zero 2 hu
  linear_combination (1/13)*hh + (1/13)*(2*u-v)*ht

theorem noncancel (hu : u ≠ 0) (hv : v ≠ 0) (he : (u+v)^2 = 6*u*v)
    (ha : a ≠ 0) (hJ : J ≠ 0) (hj : j = 1 ∨ j = 9) (hl : l = 1 ∨ l = 9)
    (h₁ : x₁^2*(81*b^3*u^2*(u-v)^3) = j*(a^3*J))
    (h₂ : x₂^2*(81*b^3*v^2*(v-u)^3) = l*(a^3*J)) (hs : 0 = x₁+x₂) : False := by
  have hh : j*v^2+l*u^2 = 0 := by
    rw [eq_neg_of_add_eq_zero_left hs.symm] at h₁
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 ha) hJ)
    linear_combination -v^2*h₁-u^2*h₂
  rcases hj with rfl|rfl <;> rcases hl with rfl|rfl
  · apply mul_ne_zero hu hv
    linear_combination (1/4)*hh - (1/4)*he
  · exact nine hu he (by linear_combination hh)
  · exact nine hv (v := u) (by linear_combination he) (by linear_combination hh)
  · apply mul_ne_zero hu hv
    linear_combination (1/36)*hh - (1/4)*he

omit [CharZero K] in
theorem monic_piece {f : Polynomial K} {m N : ℕ} (h : Piece Q P B W m N)
    (hn : 0 < N) (hm : f.Monic) (hd : f.natDegree = m) (hb : b ≠ 0)
    (hq : border Q = C b*f) : border B = f := by
  have hn' := hq.trans_ne (mul_ne_zero (C_ne_zero.mpr hb) hm.ne_zero)
  obtain ⟨c,_,hc⟩ := h.border_scalar (by rw [hq,natDegree_C_mul hb,hd]) hn' hn
  rw [hq] at hc
  have he := congrArg (fun p : Polynomial K => p.coeff m) hc
  have htop : f.coeff m = 1 := hd ▸ hm.coeff_natDegree
  rw [coeff_C_mul,coeff_mul_C,htop,h.monic.border_top,one_mul,mul_one] at he
  apply mul_left_cancel₀ (C_ne_zero.mpr hb)
  rw [hc,he,mul_comm]

theorem no_pair [IsAlgClosed K] (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (he : (u+v)^2 = 6*u*v) (hc : IsCoprime (cluster u) (cluster v))
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^3)
    (hq : border Q = C b*(cluster u*cluster v)^4)
    (hj : localJac 9 12 P Q = MvPolynomial.C J*x K^16)
    (h : Piece Q (x K^36*P^2) B W 24 128) (hr : entry W 44 23 = 0) : False := by
  have hm (z : K) : (cluster z^4).Monic := (monic_X_pow_sub_C _ (by decide)).pow _
  have hd (z : K) : (cluster z^4).natDegree = 12 := by
    rw [cluster,natDegree_pow,natDegree_X_pow_sub_C]
  have hB : border B = cluster u^4*cluster v^4 := by
    apply monic_piece h (by decide) ((hm u).mul (hm v)) _ hb (by rw [hq,mul_pow])
    rw [natDegree_mul (hm u).ne_zero (hm v).ne_zero,hd,hd]
  obtain ⟨U,V,S,T,h₁,h₂,hu',hv',hs⟩ := h.split (k := 12) (l := 12) (by decide) (by decide)
    (hm u) (hd u) (hm v) (hd v) hB hc.pow (by decide : 44 < 128)
  obtain ⟨j,hj',e₁⟩ := orbit hu huv ha hb hJ hp hq hj h₁ hu'
  rw [mul_comm (cluster u)] at hp hq
  obtain ⟨l,hl,e₂⟩ := orbit hv huv.symm ha hb hJ hp hq hj h₂ hv'
  exact noncancel hu hv he ha hJ hj' hl e₁ e₂ (hr.symm.trans hs)

end J2.OneThirtyTwo
