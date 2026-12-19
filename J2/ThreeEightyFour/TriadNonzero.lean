module

public import J2.ThreeEightyFour.TriadTests

/-! # The common derivative multiplier cannot vanish -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Packet
open MvPolynomial (pderiv)

variable {p q : Place K} {t : Packet K 7} {l : K[X]} {hl : l.natDegree ≤ 1} {e : K}

omit [CharZero K] in
theorem eliminate (h : Chart b u f g p q)
    (he : along (base b)^8*P = (step t c e 0 l hl).expand b u f g) :
    along (base b)^7*P = t.expand b u f g +
      along (base b)*(MvPolynomial.C c*cubic b u f g^15)*W b f^3 := by
  have hd := D_ne b
  have hv := linear h (l := l) (hl := hl) (t := t) (r := 0) (c := c) (e := e)
    (by rw [← he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  rw [peel _ _ _ _ _ _ _ _ hv,show 8 = 7+1 from rfl,pow_succ',mul_assoc] at he
  have hh := mul_left_cancel₀ hd he
  have hm := (Smooth.deep b P (by decide : 6 ≤ 7)).sub (t.smooth b u f g)
  rw [hh,add_assoc,add_sub_cancel_left] at hm
  have hs := Smooth.core b u f g
  have ha := (Smooth.scalar _ (c*u+e)).mul (hs.pow (2*7+1))
  have hb := (Smooth.horizontal _ (base b)).mul ((Smooth.scalar _ c).mul (hs.pow (2*7+1)))
  have ha' := Smooth.small_term ha hb (Smooth.W_dy b f) hd hm (.inl (dvd_mul_right _ _))
  have hz := D_scalar (h.coprime.pow_right.dvd_of_dvd_mul_right ha')
  rw [hz,map_zero,zero_mul,zero_mul,add_zero] at hh
  exact hh

theorem nonzero (h : Chart b u f g p q) (hs : Rows P b c f) (hp : Pair P Q b)
    {T : Packet K 8} (he : along (base b)^8*P = T.expand b u f g)
    (ht : T.Fits a v) : v ≠ 0 := by
  rintro rfl
  cases T with | step t c₁ e₁ r₁ l₁ hl₁ =>
  have hc := leading hs he
  cases t with | step t c₂ e₂ r₂ l₂ hl₂ =>
  simp only [Fits,zero_mul] at ht
  obtain ⟨⟨_,rfl⟩,rfl⟩ := ht
  have hh := eliminate h he
  have hd := D_ne b
  have hm : along (base b) ∣ (step t c₂ e₂ 0 l₂ hl₂).expand b u f g := by
    rw [eq_sub_of_add_eq hh.symm]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hv := linear h hm
  rw [peel _ _ _ _ _ _ _ _ hv,show 7 = 6+1 from rfl,pow_succ',mul_assoc,
    mul_assoc (along (base b)) (MvPolynomial.C c₁ * _),← mul_add] at hh
  have hh' := mul_left_cancel₀ hd hh
  have H := (Smooth.deep b P (by decide : 6 ≤ 6)).sub (t.smooth b u f g)
  let L := MvPolynomial.C (c₂*u+e₂)*cubic b u f g^13
  let N := MvPolynomial.C c₁*cubic b u f g^15 +
    along (base b)*(MvPolynomial.C c₂*cubic b u f g^13)
  have ha : Smooth (along (base b)) (L*W b f+N*W b f^3) := by
    rw [hh'] at H
    convert H using 1
    unfold L N
    norm_num
    ring
  have hC := Smooth.core b u f g
  have hL : Smooth (along (base b)) L := (Smooth.scalar _ _).mul (hC.pow _)
  have hN : Smooth (along (base b)) N :=
    ((Smooth.scalar _ _).mul (hC.pow _)).add
      ((Smooth.horizontal _ _).mul ((Smooth.scalar _ _).mul (hC.pow _)))
  have hn : IsCoprime (along (base b)) N :=
    ((cp_scalar _ hc).mul_right h.coprime.pow_right).add_mul_left_right _
  have hz : along (base b) ∣ L → L = 0 := by
    intro hx
    have hs' := D_scalar (h.coprime.pow_right.dvd_of_dvd_mul_right hx)
    simp [L,hs']
  exact hs.nonzero hp (W_long (Smooth.double hL hN (Smooth.W_dy b f) hd (along_dy _)
    ha hn hz) hs.low)

end Packet

end J2.ThreeEightyFour.Triad
