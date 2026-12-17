module

public import J2.CommonRow.Index
public import J2.TwoHundred.Seven.Reverse
public import J2.Twisted.Raw

/-! # A second common expansion with orders four and five -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}
    {T W : Plane K} {g m : K[X]} {d i j n : ℕ} {p q w c : K}
    {F G : ℕ → Plane K → Plane K → Plane K}

/-- After removing the common power of the parameter, the two orders
are four and five. The new source has a nonconstant leading polynomial. -/
structure Reduced (d n : ℕ) (P U : Plane K) (m : K[X]) : Prop where
  pos : 0 < d
  short : n < 3*d
  monic : m.Monic
  proper : ∃ z, 0 < m.rootMultiplicity z ∧ m.rootMultiplicity z < m.natDegree
  left : ∃ p : K, p ≠ 0 ∧ border P = C p*m^4
  right : ∃ q : K, q ≠ 0 ∧ border U = C q*m^5
  jac : ∃ c : K, First (localJac (↑(4*d:ℕ)) (↑(5*d:ℕ)) P U) n (C c*m^6)

theorem reduce (h : Column 2 3 (2*d) (7*d+n) P Q f) (hm : f.Monic)
    (hn : 0 < n) (hs : n < 3*d) (ef : Expansion 2 3 F)
    (e : First (F (2*d) P Q) (7*d) g) :
    ∃ m U, f = m^2 ∧ F (2*d) P Q = x K^(7*d)*U ∧ Reduced d n P U m := by
  have hd : 0 < d := by omega
  have hl := h.law ef e
  have orders (t : K) : 2*g.rootMultiplicity t = 5*f.rootMultiplicity t := by
    have he := hl.orders (by omega) t
    apply Nat.eq_of_mul_eq_mul_left hd
    linear_combination he
  obtain ⟨m,hM,rfl⟩ := monic_pow_of_orders hm (by decide : 0 < 2) (by
    intro t
    have := orders t
    omega)
  obtain ⟨p,hp,hP⟩ := h.first
  obtain ⟨z,hz,hz'⟩ := h.proper
  rw [order_pow hM.ne_zero] at hz hz'
  rw [natDegree_pow] at hz'
  obtain ⟨U,he,hu⟩ := e.eq
  refine ⟨m,U,rfl,he,hd,hs,hM,⟨z,by omega,by omega⟩,
    ⟨p,hp,by rw [hP,← pow_mul]⟩,?_,?_⟩
  · rw [hu]
    refine Twisted.scalar_of_dvd e.ne (GD.dvd_of_orders (pow_ne_zero _ hM.ne_zero)
      (fun t => ?_)) ?_
    · have := orders t
      rw [order_pow hM.ne_zero] at this ⊢
      omega
    have hdeg := hl.degree
    rw [natDegree_pow] at hdeg ⊢
    apply le_of_eq
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hd)
    linear_combination hdeg
  obtain ⟨c,hc⟩ := h.jac ef
  rw [he,show (↑(2:ℕ):ℤ)*↑(2*d:ℕ) = ↑(4*d:ℕ) by push_cast; ring,
    show 2*3*(2*d) = 12*d by omega,← pow_mul] at hc
  have hpad := localJac_pad (show (↑(5*d:ℕ):ℤ) ≤ ↑(12*d:ℕ) by omega) (↑(4*d:ℕ)) P U
  rw [show ((↑(12*d:ℕ):ℤ)-↑(5*d:ℕ)).toNat = 7*d by omega] at hpad
  rw [hpad] at hc
  obtain ⟨V,hV,hv⟩ := hc.eq
  rw [pow_add,mul_assoc] at hV
  exact ⟨c,hc.ne,V,mul_left_cancel₀
    (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) hV,hv⟩

namespace Reduced

variable (h : Reduced d n P U m)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem scale (ha : a ≠ 0) : Reduced d n P (MvPolynomial.C a*U) m := by
  obtain ⟨q,hq,he⟩ := h.right
  obtain ⟨c,hc⟩ := h.jac
  obtain ⟨W,hw,hW⟩ := hc.eq
  refine ⟨h.pos,h.short,h.monic,h.proper,h.left,⟨a*q,mul_ne_zero ha hq,?_⟩,a*c,?_⟩
  · rw [map_mul,border_C,he,map_mul,mul_assoc]
  rw [map_mul,mul_assoc]
  exact ⟨mul_ne_zero (C_ne_zero.mpr ha) hc.ne,MvPolynomial.C a*W,
    by rw [localJac_C_mul,hw,mul_left_comm],by rw [map_mul,border_C,hW]⟩

omit [IsAlgClosed K] in
theorem source (eg : Expansion 4 5 G) : ∃ c : K,
    First (localJac (↑(4:ℕ)*↑d) (↑(4*5*d:ℕ)) P (G d P U)) n (C c*m^21) := by
  obtain ⟨q,hq,he⟩ := h.right
  obtain ⟨c,hc⟩ := h.jac
  have ht := eg.leadingJac (by decide) h.pos (by
    rw [he]; exact mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ h.monic.ne_zero)) hc
  refine ⟨4*q^3*c,?_⟩
  convert ht using 1
  rw [he]
  simp only [map_mul,map_ofNat,map_pow,Nat.reduceSub]
  ring

omit [IsAlgClosed K] in
theorem exists_first (eg : Expansion 4 5 G) : ∃ i g, First (G d P U) i g := by
  obtain ⟨_,ht⟩ := h.source eg
  exact First.exists_of_ne fun he => ht.nonzero (by simp [he,localJac,radial])

theorem law (eg : Expansion 4 5 G) (e : First (G d P U) i g) :
    Law d (4*5*d) n m i g := by
  obtain ⟨q,hq⟩ := h.source eg
  obtain ⟨p,hp,hP⟩ := h.left
  obtain ⟨z,hz,hz'⟩ := h.proper
  have := h.short
  exact CommonRow.law (by decide) h.pos hp h.monic.ne_zero hz hz' hP hq (by omega) e

end Reduced

end J2.TwinTwelve
