module

public import J2.ThreeEightyFour.TriadWindow

/-! # The first two local coefficients of the horizontal factors -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Place
omit [CharZero K] [IsAlgClosed K]
variable {p : Place K} {L M : ℤ}

theorem Trace.lower_one (h : p.Trace P L f g) (hl : M+1 = L) :
    p.Trace P M 0 f := by
  obtain ⟨N,i,R,hb,hi,he,rfl,rfl⟩ := h
  refine ⟨N+1,i+1,x K*R,hb.mono (by omega),by omega,?_,by simp,by simp [first]⟩
  rw [window_raise hb (by omega : N ≤ N+1),he,show N+1-N=1 by ring,pow_succ]
  norm_num
  ring

theorem Trace.pow (h : p.Trace P L f g) (n : ℕ) :
    p.Trace (P^n) (n*L) (f^n) (n*f^(n-1)*g) := by
  obtain ⟨N,i,R,hb,hi,he,rfl,rfl⟩ := h
  have hu := (show p.View P N (x K^i*R) from ⟨hb,he⟩).pow n
  refine ⟨n*N,i*n,R^n,hu.bound,?_,by rw [hu.value,mul_pow,pow_mul],map_pow _ _ _,?_⟩
  · rw [Nat.cast_mul,hi]
    ring
  simp [first,smul_eq_mul,mul_assoc]

theorem trace_C (p : Place K) (c : K) : p.Trace (MvPolynomial.C c) 0 (C c) 0 :=
  ⟨0,0,MvPolynomial.C c,(view_C p c).bound,by decide,by simp [(view_C p c).value],
    by simp,by simp [first]⟩

theorem trace_along (p : Place K) (g : K[X]) :
    p.Trace (along g) 0 (C (g.eval p.a)) 0 := by
  obtain ⟨R,h⟩ := p.view_along g
  exact ⟨0,0,_,h.bound,by decide,by rw [h.value,pow_zero,one_mul],
    by simp,by simp [first]⟩

theorem trace_D (h : Root b p.a d) :
    p.Trace (along (base b)) 6 (C d) 0 := by
  exact ⟨-3,0,_,(view_D h).bound,by decide,by rw [(view_D h).value,pow_zero,one_mul],
    by simp,by simp [first]⟩

def E (d : K) := x K^6 + MvPolynomial.C d

def wave (p : Place K) (d : K) (G : Plane K) :=
  E d ^ 2 * (MvPolynomial.C p.z + MvPolynomial.C p.e*x K^2 + x K^3*y K) - x K^4*G

theorem view_W (h : Root b p.a d) (f : K[X]) : ∃ R, p.View (W b f) 2
    (p.wave d (MvPolynomial.C (f.eval p.a) + x K^6*R)) := by
  obtain ⟨R,hg⟩ := p.view_along f
  refine ⟨R,?_⟩
  rw [W,map_pow]
  have h₁ : p.View ((along (base b))^2*y K) 2 _ :=
    ((view_D h).pow 2).mul p.view_Y
  exact h₁.sub (hg.raise (by decide : (0:ℤ) ≤ 2))

theorem trace_W (h : Root b p.a d) (f : K[X]) :
    p.Trace (W b f) (-4) (C (d^2*p.z)) 0 := by
  obtain ⟨R,hr⟩ := view_W h f
  exact ⟨2,0,_,hr.bound,by decide,by rw [hr.value,pow_zero,one_mul],
    by simp [wave,E],by simp [wave,E,first]⟩

end Place

end J2.ThreeEightyFour.Triad
