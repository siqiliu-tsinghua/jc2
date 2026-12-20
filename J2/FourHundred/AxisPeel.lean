module

public import J2.FourHundred.AxisFiber
import J2.Residue.Terminal
import J2.Univariate.Orders

/-! # Peeling columns in blocks of thirty before reaching the Jacobian source -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

structure Approx (P R : Plane K) (m : ℕ) (f : K[X]) : Prop where
  image : Image m R f
  order : x K^(m-219) ∣ localJac 90 m P R

namespace Approx

theorem row (h : Approx P R m f) (hm : 219 < m) :
    RowRel 90 m (border P) (border R) := by
  obtain ⟨T,hT⟩ := h.order
  have he := congrArg border hT
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by omega),zero_mul,sub_eq_zero] at he
  exact he.trans (mul_comm ..)

theorem step (h : Approx P R (m+1) f) (hm : 219 ≤ m) (hr : border R = 0) :
    ∃ T, Approx P T m f := by
  obtain ⟨T,rfl⟩ := x_dvd hr
  have he := h.order
  rw [Nat.cast_add,Nat.cast_one,localJac_x_mul,show m+1-219 = m-219+1 by omega,pow_succ',
    mul_dvd_mul_iff_left (show x K ≠ 0 from MvPolynomial.X_ne_zero _)] at he
  exact ⟨T,h.image.strip,he⟩

theorem sub (h : Approx P R m f) (t : Approx P U m p) : Approx P (R-U) m (f-p) :=
  ⟨h.image.sub t.image,by rw [localJac_sub]; exact dvd_sub h.order t.order⟩

theorem scale (h : Approx P R m f) (t : K) :
    Approx P (MvPolynomial.C t*R) m (C t*f) :=
  ⟨h.image.scale t,by rw [localJac_C_mul]; exact dvd_mul_of_dvd_right h.order _⟩

end Approx

namespace Fiber
variable (g : Fiber P Q z J p q)
include g

theorem monomial (he : m = i*90+j*150) (hl : m ≤ 450) :
    Approx P (P^i*Q^j) m (p^i*q^j) := by
  have hh : (m:ℤ) = i*90+(j:ℤ)*150 := by exact_mod_cast he
  refine ⟨by rw [he]; exact (g.rowP.pow i).mul (g.rowQ.pow j),?_⟩
  rw [localJac_combination hh,show localJac 90 150 P Q = MvPolynomial.C J*x K^231 from g.equation]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _) _

theorem nonzero : border P ≠ 0 := by rw [g.first]; exact pow_ne_zero _ g.monic.ne_zero

variable [CharZero K]

theorem skip (h : Approx P R m f) (hm : 219 < m) (hd : ¬30 ∣ m) : border R = 0 := by
  by_contra hn
  have hp : 0 < (border P).natDegree := by rw [g.first,natDegree_pow,g.degree]; decide
  have he := (h.row hm).orders (by decide) g.nonzero hn hp z
  rw [g.first,order_pow g.monic.ne_zero,g.mark] at he
  norm_num at he
  omega

theorem block (h : Approx P R m f) (hm : 219 ≤ n) (hs : n < m)
    (hg : ∀ k : ℕ, n < k → k < m → ¬30 ∣ k) (hz : border R = 0) :
    ∃ T, Approx P T n f := by
  induction m using Nat.strong_induction_on generalizing R with
  | h m ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨T,t⟩ := h.step (by omega) hz
    rcases (show n ≤ l by omega).eq_or_lt with rfl|hl
    · exact ⟨T,t⟩
    exact ih l (by omega) t hl (fun k hk ha => hg k hk (by omega))
      (g.skip t (by omega) (hg l hl (by omega)))

theorem correct (h : Approx P R m f) (hm : 219 ≤ n) (hs : n < m)
    (hg : ∀ k : ℕ, n < k → k < m → ¬30 ∣ k) (he : m = i*90+j*150) (hl : m ≤ 450) :
    ∃ c : K, ∃ T, Approx P T n (f-C c*(p^i*q^j)) := by
  have t := g.monomial he hl
  have hh : border (P^i*Q^j) ≠ 0 := by
    rw [map_mul,map_pow,map_pow,g.first,g.second]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ g.monic.ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ g.monic.ne_zero))
  obtain ⟨c,hc⟩ : ∃ c, border R = C c*border (P^i*Q^j) := by
    by_cases hn : border R = 0
    · exact ⟨0,by simp [hn]⟩
    obtain ⟨c,_,hw⟩ := (h.row (by omega)).unique (t.row (by omega)) (by decide) g.nonzero hn hh
    exact ⟨c,hw⟩
  exact ⟨c,g.block (h.sub (t.scale c)) hm hs hg (by rw [map_sub,map_mul,border_C,hc,sub_self])⟩

end Fiber

end J2.FourHundred.Axis
