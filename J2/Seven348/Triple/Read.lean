module

public import J2.Seven348.Triple.Normal
public import J2.Seven348.Triple.Quotient

/-! # The physical mass and the two moving rows -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles
open scoped Classical

open TwoTwentyEight DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D E G H F U V A B a b : K[X]}
    {c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

def velocity (B : K[X]) (z g a : K) := (derivative B).eval z + a*g*B.eval z

def bend (B : K[X]) (z g h a b : K) :=
  (taylor z B).coeff 2+a*g*(derivative B).eval z+(a*h+b*g^2)*B.eval z

theorem first_coeff (F G : K[X]) (hk : k+1 ≠ 7) :
    (firstRow g c F G).coeff (k+1) = 2*G.coeff (k+1)-14*g*F.coeff k := by
  simp only [firstRow,coeff_add,coeff_sub,mul_assoc,coeff_ofNat_mul,coeff_C_mul,coeff_X_mul,
    coeff_X_pow,ite_eq_right hk]
  ring

theorem second_coeff (F G H : K[X]) :
    (rowTwo g h F G H).coeff (k+2) =
      4*H.coeff (k+2)-28*g*G.coeff (k+1)+(112*g^2-28*h)*F.coeff k := by
  simp only [rowTwo,sub_mul,coeff_add,coeff_sub,mul_assoc,coeff_ofNat_mul,coeff_C_mul,
    coeff_X_mul,coeff_X_pow_mul,← map_pow]

theorem read (p : Window z T ε g h)
    (t : Site P Q (MvPolynomial.C (ε^7)⁻¹*center z Z) m J)
    (he : C d*coeffX Z i = T^k*B) (hk : k+1 ≠ 7) (hi : 2*i+k=14) (c : K) :
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    let H := line 14 2 W
    d*F.coeff k = (ε^7)⁻¹*ε^k*B.eval z ∧
    d*(firstRow g c F G).coeff (k+1) =
      2*(ε^7)⁻¹*ε^k*velocity B z g (k-7) ∧
    d*(rowTwo g h F G H).coeff (k+2) =
      4*(ε^7)⁻¹*ε^k*bend B z g h (k-7) ((k.choose 2:K)-7*k+28) := by
  obtain ⟨h₀,h₁,h₂⟩ := p.row he
  dsimp only
  rw [first_coeff _ _ hk,second_coeff,
    line_entry (d := 14) t.z (i := 0) (j := k) (k := i) (by omega),
    line_entry (d := 14) t.z (i := 1) (j := k+1) (k := i) (by omega),
    line_entry (d := 14) t.z (i := 2) (j := k+2) (k := i) (by omega),
    entry_scale,entry_scale,entry_scale]
  unfold velocity bend
  refine ⟨?_,?_,?_⟩
  · linear_combination (ε^7)⁻¹*h₀
  · linear_combination 2*(ε^7)⁻¹*h₁-14*g*(ε^7)⁻¹*h₀
  linear_combination 4*(ε^7)⁻¹*h₂-28*g*(ε^7)⁻¹*h₁+(112*g^2-28*h)*(ε^7)⁻¹*h₀

structure Highlights (F G H M D B : K[X]) (z g h ε : K) : Prop where
  f₀ : F.coeff 14 = ε^7*M.eval z
  g₀ : G.coeff 15 = 2*ε^7*velocity M z g 7
  h₀ : H.coeff 16 = 4*ε^7*bend M z g h 7 21
  f₁ : 2*F.coeff 12 = ε^5*D.eval z
  g₁ : 2*G.coeff 13 = 2*ε^5*velocity D z g 5
  h₁ : 2*H.coeff 14 = 4*ε^5*bend D z g h 5 10
  f₅ : F.coeff 4 = (ε^3)⁻¹*B.eval z
  g₅ : G.coeff 5 = 2*(ε^3)⁻¹*velocity B z g (-3)
  h₅ : H.coeff 6 = 4*(ε^3)⁻¹*bend B z g h (-3) 6

theorem highlights [CharZero K] (p : Window z T ε g h)
    (t : Site P Q (MvPolynomial.C (ε^7)⁻¹*center z Z) m J)
    (hM : coeffX Z 0 = T^14*M) (hD : 2*coeffX Z 1 = T^12*D)
    (hB : coeffX Z 5 = T^4*B) (c : K) :
    let W := MvPolynomial.C (ε^7)⁻¹*center z Z
    let F := line 14 0 W
    let G := line 14 1 W
    let H := line 14 2 W
    Highlights F (firstRow g c F G) (rowTwo g h F G H) M D B z g h ε := by
  have u := read p t (d := 1) (i := 0) (k := 14) (B := M) (by simpa using hM)
    (by decide) rfl c
  have v := read p t (d := 2) (i := 1) (k := 12) (B := D) (by rw [map_ofNat,hD])
    (by decide) rfl c
  have w := read p t (d := 1) (i := 5) (k := 4) (B := B) (by simpa using hB)
    (by decide) rfl c
  have he := p.unit
  norm_num only [Nat.choose,one_mul] at u v w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [u.1]; field_simp
  · rw [u.2.1]; field_simp
  · rw [u.2.2]; field_simp
  · rw [v.1]; field_simp
  · rw [v.2.1]; field_simp
  · rw [v.2.2]; field_simp
  · rw [w.1]; field_simp
  · rw [w.2.1]; field_simp
  rw [w.2.2]; field_simp

end J2.Seven348.Triple
