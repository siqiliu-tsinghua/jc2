module

public import J2.Seven348.Triple.Read

/-! # The finite equations for the first primitive and fifth quotient row -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles
open scoped Classical

open TwoTwentyEight DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q Z S : Plane K} {T M L D E G H F U V A B a b : K[X]}
    {c d j e g h z w u m J ε : K} {s : Finset K} {n i k : ℕ}

open Check OneSixtyEight.Seven

structure Dynamics (M D B : K[X]) (z g h k u w a b : K) : Prop where
  g₀ : 2*velocity M z g 7 = 13*w*M.eval z
  g₁ : 2*velocity D z g 5 = 28*u*M.eval z+9*w*D.eval z
  g₅ : 2*velocity B z g (-3) = -2*u*k-7*w*B.eval z
  h₀ : bend M z g h 7 21 = 4*w*velocity M z g 7+3*b*M.eval z
  h₁ : bend D z g h 5 10 = 8*u*velocity M z g 7+3*w*velocity D z g 5+
    20*a*M.eval z+2*b*D.eval z
  h₅ : bend B z g h (-3) 6 = -w*velocity B z g (-3)-2*a*k-2*b*B.eval z

variable [CharZero K] {v y : K}

theorem dynamics (p : Motion F G H u w v y) (t : Highlights F G H M D B z g h ε)
    (he : ε ≠ 0) (hf : ε*F.coeff 6 = j) :
    Dynamics M D B z g h j (ε^2*u) w (ε^2*v/12) (y/4) := by
  have eq : F.coeff 6 = j/ε := by rw [← hf]; field_simp
  have hu := t.g₁
  have hd := t.h₁
  have hl := t.f₁
  constructor
  · have ht := p.g₀
    rw [t.g₀,t.f₀] at ht
    apply mul_left_cancel₀ (pow_ne_zero 7 he)
    linear_combination ht
  · have ht := p.g₁
    rw [t.f₀] at ht
    apply mul_left_cancel₀ (pow_ne_zero 5 he)
    linear_combination 2*ht-hu+9*w*hl
  · have ht := p.g₅
    rw [t.g₅,eq,t.f₅] at ht
    field_simp at ht
    linear_combination ht
  · have ht := p.h₀
    rw [t.g₀,t.f₀,t.h₀] at ht
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (24:K) ≠ 0) (pow_ne_zero 7 he))
    linear_combination ht
  · have ht := p.h₁
    rw [t.g₀,t.f₀] at ht
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (12:K) ≠ 0) (pow_ne_zero 5 he))
    linear_combination ht-3*hd+18*w*hu+6*y*hl
  have ht := p.h₅
  rw [t.g₅,t.h₅,eq,t.f₅] at ht
  field_simp at ht
  apply mul_left_cancel₀ (by norm_num : (24:K) ≠ 0)
  linear_combination ht

structure Position (M D B : K[X]) (z ε g h J : K) : Prop where
  read : ∃ (d : K) (σ : ℕ → K), d ≠ 0 ∧ Frame σ ∧ value σ 257 = value σ 263 ∧
    ε*(M.eval z)^5*d^17*(value σ 101*value σ 197) = J ∧
    D.eval z = M.eval z*d*value σ 71 ∧ B.eval z = M.eval z*d^5*value σ 257 ∧
    ∃ u w a b, Dynamics M D B z g h (M.eval z*d^4*value σ 257) u w a b

theorem position [IsAlgClosed K] {R : Plane K}
    (q : Cleared.Sites P Q R T J s M) (t : Cleared.Clearing P Q Z s n)
    (hz : z ∈ s) (p : Window z (nodes s) ε g h)
    (hd : coeffX P 1 = nodes s^12*M*D) (hb : coeffX Z 5 = nodes s^4*B) :
    Position M D B z ε g h J := by
  have he := p.unit
  have hn := q.unit z hz
  have site := t.site q hz p.simple.symm
  obtain ⟨d,σ,r⟩ := site.normalize
  obtain ⟨u,w,a,b,c,hr⟩ := motion t hz p site
  obtain ⟨hM,hD⟩ := initial q t hd
  have hl := highlights p site hM hD hb c
  refine ⟨ε^2*d,σ,mul_ne_zero (pow_ne_zero _ he) r.dn,r.frame,r.same,?_,?_,?_,_,_,_,_,
    dynamics hr hl he ?_⟩
  · rw [← r.constant]; ring
  · have ht := r.mother 1 12 rfl
    rw [Cleared.lead hz (show coeffX P 1 = nodes s^12*(M*D) by rw [hd,mul_assoc]),
      p.simple,Polynomial.eval_mul,pow_one] at ht
    change ε^12*(M.eval z*D.eval z) = _*d*value σ 71 at ht
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 he) hn)
    linear_combination ht
  · have ht := r.quotient 5 4 rfl
    rw [entry_scale,Cleared.lead hz hb,p.simple] at ht
    change (ε^7)⁻¹ * (ε^4*B.eval z) = ε^7*M.eval z*d^5*value σ 263 at ht
    field_simp at ht
    rw [r.same]
    linear_combination ht
  rw [line_entry (d := 14) site.z (i := 0) (j := 6) (k := 4) rfl,r.quotient 4 6 rfl]
  change ε*(ε^7*M.eval z*d^4*value σ 257) = _
  ring

end J2.Seven348.Triple
