module

public import J2.Triple.Small
public import J2.Local.Right
public import J2.Crossing.Direct

/-! # The direct triple family of §3.5 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct
open Triple (mother)

variable {K : Type*} [Field K] {P Q H : Plane K} {z α p q J : K} {k r s : ℕ}

structure Family (k r s : ℕ) : Prop where
  pos : 0 < k
  left : r = 2*k+1
  right : s = 3*k+1
  cop : Nat.Coprime r s
  terminal : Sieve.children r s 4 3 3 (Sieve.survives r s 3) = false

theorem two : Family 2 5 7 := by constructor <;> decide +kernel
theorem three : Family 3 7 10 := by constructor <;> decide +kernel
theorem four : Family 4 9 13 := by constructor <;> decide +kernel
theorem five : Family 5 11 16 := by constructor <;> decide +kernel

theorem Family.reduced (h : Family k r s) : Nat.Coprime (4*k+1) s := by
  have hh := h.right
  let d := (4*k+1).gcd s
  have h₁ : d ∣ 4*s := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have h₂ : d ∣ 3*(4*k+1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have : d ∣ 1 := by
    rw [show 1 = 4*s-3*(4*k+1) by omega]; exact Nat.dvd_sub h₁ h₂
  exact Nat.eq_one_of_dvd_one this

structure Pair (k r s : ℕ) (P Q : Plane K) (α p q J : K) : Prop where
  family : Family k r s
  an : α ≠ 0
  pn : p ≠ 0
  qn : q ≠ 0
  jn : J ≠ 0
  first : border P = Polynomial.C p * mother α ^ r
  second : border Q = Polynomial.C q * mother α ^ s
  equation : localJac (↑(r*4:ℕ)) (↑(s*4:ℕ)) P Q = C J * x K^((r+s)*4-3)
  lowP : Bound (inward (↑(4*k+1:ℕ)) s) P (-(↑(4*k+1:ℕ)*↑(r*3:ℕ)))
  lowQ : Bound (inward (↑(4*k+1:ℕ)) s) Q (-(↑(4*k+1:ℕ)*↑(s*3:ℕ)))

variable [CharZero K] [IsAlgClosed K]

theorem terminal (u : Family k r s) (h : Chart P Q r s 4 3 3) :
    ∃ U V : Plane K, Shifts r s 3 3 P Q U V ∧ Chart U V r s 4 3 3 ∧
      Tie U V r s 3 (4*k+1) s := by
  obtain ⟨U,V,a,b,d,e,hp,h',t,v,he,_⟩ := h.terminal u.terminal
  have hr := u.left
  have hs := u.right
  have ht := v.critical_eq he h.bound (by omega)
  rw [show (r+s)*4-3 = (4*k+1)*5 by omega,show (r+s)*3-1 = s*5 by omega,
    ← mul_assoc,← mul_assoc] at ht
  obtain ⟨rfl,rfl⟩ := reduced_unique v.ap v.coprime u.reduced (Nat.eq_of_mul_eq_mul_right (by decide) ht)
  exact ⟨U,V,hp,h',t⟩

theorem input (u : Family k r s) (h : Branch P Q H z 16 r s 12 4 4 1 4 3 3) :
    ∃ U V : Plane K, ∃ α p q J : K, Pair k r s U V α p q J ∧ Level (dir 1 5) U (r*4) := by
  obtain ⟨c,hc,hcol⟩ := h.col_shape rfl
  obtain ⟨p,q,hp,hq,hf,hg⟩ := h.powers
  obtain ⟨U,V,path,h',t⟩ := terminal u h.col_chart
  have hm : (col H).comp (Polynomial.X+Polynomial.C (z^4)) =
      Polynomial.C c * mother (z^4) := by
    rw [hcol,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.mul_comp,Polynomial.pow_comp,
      Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,add_sub_cancel_right,mother]
    ring
  obtain ⟨J,hJ,hj⟩ := h'.equation
  have hP := h.leading_left.bound
  have hQ := h.leading_right.bound
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hP hQ hf hg path
  refine ⟨U,V,z^4,p*c^r,q*c^s,J,
    ⟨u,pow_ne_zero _ h.root_ne,mul_ne_zero hp (pow_ne_zero _ hc),mul_ne_zero hq (pow_ne_zero _ hc),
      hJ,?_,?_,hj,t.first,t.second⟩,?_⟩
  · rw [path.border_eq.1,centerFace_border hP hf,hm,mul_pow,map_mul,map_pow,mul_assoc]
  · rw [path.border_eq.2,centerFace_border hQ hg,hm,mul_pow,map_mul,map_pow,mul_assoc]
  · have hu := centerFace_column hP (by decide) (z^4)
    have hv := centerFace_column hQ (by decide) (z^4)
    rw [h.degrees.left] at hu
    have hh := (path.bounds (w := dir 1 5) (by intro n _ hn; rw [dir_zero,dir_one]; omega) hu hv).1
    exact hh.mono (by rw [dir_one]; omega)

end J2.Direct
