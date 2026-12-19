module

public import J2.ThreeEightyFour.TriadPacket

/-! # Variation after subtracting a constant translation of the first row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Place
omit [CharZero K] [IsAlgClosed K]
variable {p : Place K} {L M : ℤ}

def Defect (p : Place K) (P : Plane K) (L : ℤ) (v : K) (S : K[X]) :=
  ∃ A B, p.Trace P L A B ∧ B-C v*derivative A = S

theorem Defect.unique (h : p.Defect P L v A) (k : p.Defect P L v B) : A = B := by
  obtain ⟨_,_,hx,rfl⟩ := h
  obtain ⟨_,_,hy,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := hx.unique hy
  rfl

theorem Defect.add (h : p.Defect P L v A) (k : p.Defect Q L v B) :
    p.Defect (P+Q) L v (A+B) := by
  obtain ⟨_,_,hx,rfl⟩ := h
  obtain ⟨_,_,hy,rfl⟩ := k
  exact ⟨_,_,hx.add hy,by rw [map_add]; ring⟩

theorem Defect.scale (h : p.Defect P L v A) (e : Root b p.a d) (hl : M = 6+L) :
    p.Defect (along (base b)*P) M v (C d*A) := by
  obtain ⟨_,_,hx,rfl⟩ := h
  rw [hl]
  exact ⟨_,_,(trace_D e).mul hx,by simp [derivative_mul]; ring⟩

theorem Trace.skip (h : p.Trace P L A B) (hl : M+2 ≤ L) (v : K) :
    p.Defect P M v 0 :=
  ⟨_,_,h.lower hl,by simp⟩

theorem odd (h : Anchor p b d u g) (f l : K[X]) (v : K) (n : ℕ) :
    p.Defect (along l*cubic b u f g^(2*n+1)) (6*(n:ℤ)+3) v
      (C (((2*n+1:ℕ):K)*l.eval p.a*(p.bend d f-v*p.speed d))*(C (p.speed d)*X)^(2*n)) := by
  have ht := (p.trace_along l).mul ((trace_cubic h f).pow (2*n+1))
  rw [show 0+((2*n+1:ℕ):ℤ)*3=6*(n:ℤ)+3 by omega] at ht
  refine ⟨_,_,ht,?_⟩
  simp only [derivative_mul,derivative_pow,derivative_C,derivative_X,Nat.add_sub_cancel,
    map_mul,map_sub,map_natCast]
  ring

theorem even (h : Anchor p b d u g) (f : K[X]) (v r : K) (n : ℕ) :
    p.Defect (MvPolynomial.C r*along (base b)^2*W b f^2*cubic b u f g^(2*n))
      (6*(n:ℤ)+3) v (C (r*d^6*p.z^2)*(C (p.speed d)*X)^(2*n)) := by
  have ht := (((p.trace_C r).mul ((trace_D h.root).pow 2)).mul
    ((trace_W h.root f).pow 2)).mul ((trace_cubic h f).pow (2*n))
  refine ⟨_,_,ht.lower_one (by omega),?_⟩
  simp only [map_mul,map_pow,map_zero,mul_zero,sub_zero]
  ring

theorem advance (h : Anchor p b d u g) (c a r : K) (l : K[X])
    (hs : p.Defect P (6*(n:ℤ)-3) v A) :
    p.Defect (along (base b)*P + MvPolynomial.C c*cubic b u f g^(2*n+2) +
      MvPolynomial.C a*along (base b)*W b f*cubic b u f g^(2*n+1) +
      along l*cubic b u f g^(2*n+1) +
      MvPolynomial.C r*along (base b)^2*W b f^2*cubic b u f g^(2*n))
      (6*(n:ℤ)+3) v
      (C d*A + C ((((2*n+1:ℕ):K)*l.eval p.a*(p.bend d f-v*p.speed d) +
        r*d^6*p.z^2)*p.speed d^(2*n))*X^(2*n)) := by
  have hc := (p.trace_C c).mul ((trace_cubic h f).pow (2*n+2))
  have ha := (((p.trace_C a).mul (trace_D h.root)).mul (trace_W h.root f)).mul
    ((trace_cubic h f).pow (2*n+1))
  have ht := hs.scale h.root (show 6*(n:ℤ)+3=6+(6*n-3) by omega)
  have hv := (((ht.add (hc.skip (by omega) v)).add (ha.skip (by omega) v)).add
    (odd h f l v n)).add (even h f v r n)
  convert hv using 1
  simp only [map_add,map_mul,map_pow,mul_pow]
  ring

end Place

end J2.ThreeEightyFour.Triad
