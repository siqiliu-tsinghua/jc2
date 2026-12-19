module

public import J2.ThreeEightyFour.TriadLeading

/-! # The two horizontal divisibilities for vertical derivatives -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

open MvPolynomial (pderiv)
omit [CharZero K] [IsAlgClosed K]

structure Smooth (D P : Plane K) : Prop where
  one : D^3 ∣ pderiv 1 P
  two : D^6 ∣ pderiv 1 (pderiv 1 P)

variable {D : Plane K}
namespace Smooth

theorem flat (D : Plane K) (h : pderiv 1 P = 0) : Smooth D P :=
  ⟨by rw [h]; exact dvd_zero _,by rw [h,map_zero]; exact dvd_zero _⟩

theorem horizontal (D : Plane K) (g : K[X]) : Smooth D (along g) := flat _ (along_dy _)
theorem scalar (D : Plane K) (c : K) : Smooth D (MvPolynomial.C c) := flat _ (by simp)

theorem add (h : Smooth D P) (k : Smooth D Q) : Smooth D (P+Q) :=
  ⟨by rw [map_add]; exact dvd_add h.one k.one,by rw [map_add,map_add]; exact dvd_add h.two k.two⟩

theorem sub (h : Smooth D P) (k : Smooth D Q) : Smooth D (P-Q) :=
  ⟨by rw [map_sub]; exact dvd_sub h.one k.one,by rw [map_sub,map_sub]; exact dvd_sub h.two k.two⟩

theorem mul (h : Smooth D P) (k : Smooth D Q) : Smooth D (P*Q) := by
  have hh : D^6 ∣ pderiv 1 P*pderiv 1 Q := by simpa [← pow_add] using mul_dvd_mul h.one k.one
  constructor
  · rw [MvPolynomial.pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left h.one _) (dvd_mul_of_dvd_right k.one _)
  simp only [MvPolynomial.pderiv_mul,map_add]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.two _) hh)
    (dvd_add hh (dvd_mul_of_dvd_right k.two _))

theorem pow (h : Smooth D P) (n : ℕ) : Smooth D (P^n) := by
  induction n with
  | zero => exact flat D (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem deep (b : K) (P : Plane K) (hn : 6 ≤ n) :
    Smooth (along (base b)) (along (base b)^n*P) := by
  have he : pderiv 1 (along (base b)^n) = 0 := by rw [← map_pow,along_dy]
  constructor <;> simp only [MvPolynomial.pderiv_mul,he,zero_mul,zero_add] <;>
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem W_dy (b : K) (f : K[X]) : pderiv 1 (W b f) = along (base b)^2 := by
  simp [W,along_dy]

theorem coord (b : K) (f : K[X]) :
    Smooth (along (base b)) (along (base b)*W b f) := by
  have he : pderiv 1 (along (base b)*W b f) = along (base b)^3 := by
    rw [MvPolynomial.pderiv_mul,along_dy,zero_mul,zero_add,W_dy]; ring
  refine ⟨he.symm ▸ dvd_refl _,?_⟩
  rw [he,← map_pow along (base b) 3,along_dy]
  exact dvd_zero _

theorem core (b u : K) (f g : K[X]) :
    Smooth (along (base b)) (cubic b u f g) := by
  rw [cubic,mul_assoc (MvPolynomial.C u)]
  apply Smooth.sub _ (horizontal _ _)
  apply Smooth.add _ ((scalar _ _).mul (coord b f))
  have he : pderiv 1 (along (base b)^2*W b f^3) =
      3*along (base b)^4*W b f^2 := by
    simp [along_dy,W_dy,smul_eq_mul]; ring
  constructor
  · exact ⟨3*along (base b)*W b f^2,by rw [he]; ring⟩
  have hc : pderiv 1 (3 : Plane K) = 0 := by
    rw [show (3:Plane K) = 1+1+1 by norm_num]
    simp
  exact ⟨6*W b f,by rw [he]; simp [along_dy,W_dy,smul_eq_mul,hc]; ring⟩

end Smooth

theorem Packet.smooth (b u : K) (f g : K[X]) (t : Packet K n) :
    Smooth (along (base b)) (t.expand b u f g) := by
  have hd := Smooth.horizontal (along (base b)) (base b)
  have hh := Smooth.core b u f g
  have hw := Smooth.coord b f
  induction t with
  | start c => exact Smooth.scalar _ _
  | @step n t c e r l hl ih =>
    rw [Packet.expand,Packet.render,mul_assoc (MvPolynomial.C e),mul_assoc (MvPolynomial.C r),
      ← mul_pow]
    exact ((((hd.mul ih).add ((Smooth.scalar _ _).mul (hh.pow _))).add
      (((Smooth.scalar _ _).mul hw).mul (hh.pow _))).add
      ((Smooth.horizontal _ _).mul (hh.pow _))).add
      (((Smooth.scalar _ _).mul (hw.pow 2)).mul (hh.pow _))

end J2.ThreeEightyFour.Triad
