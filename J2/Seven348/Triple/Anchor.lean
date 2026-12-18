module

public import J2.Seven348.Triple.Transport
public import J2.Seven348.Triple.Marks

/-! # All sevenfold angles have the same reduced dilation -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {z g h k u w a b d e : K}
    {M D B T U : K[X]} {y i j l v t r p q ξ : ResidueField A}
    {N S Y W Z : Polynomial (ResidueField A)}

open OneSixtyEight.Seven Check

variable {σ : ℕ → K} {d₀ J θ ε : K}

structure Local (T M D B : K[X]) (J z d : K) (σ : ℕ → K) : Prop where
  unit : d ≠ 0
  frame : Frame σ
  same : value σ 257 = value σ 263
  clock : (derivative T).eval z*(M.eval z)^5*d^17*(value σ 101*value σ 197) = J
  first : D.eval z = M.eval z*d*value σ 71
  fifth : B.eval z = M.eval z*d^5*value σ 257
  shape : ∃ g h, Window z T ((derivative T).eval z) g h ∧
    ∃ u w a b, Dynamics M D B z g h (M.eval z*d^4*value σ 257) u w a b

structure Record (T M D B : K[X]) (s z : K) : Prop where
  unit : M.eval z ≠ 0
  balance : (derivative T).eval z*(M.eval z)^5 = (M.coeff 2-T.coeff 2)^17
  first : D.eval z = -2*s*M.eval z
  fifth : B.eval z = s*M.eval z
  shape : ∃ ε g h, Window z T ε g h ∧
    ∃ u w a b, Dynamics M D B z g h (M.eval z) u w a b

variable [CharZero K] [CharP (ResidueField A) 17]

theorem Local.phase (h : Local T M D B J z d σ) (p : Projection A T M S N)
    (hy : Red A z y) (hm : Packed.monicVal (169*θ) Conjugate.terms = 0)
    (ht : Red A θ 7) (hn : θ ≠ value σ 257) :
    Red A (J/(17*d^17)) ((N.coeff 2-S.coeff 2)^17*7) := by
  obtain ⟨_,_,hr⟩ := Conjugate.marks hm ht hn h.frame h.same
  obtain ⟨_,_,w,_⟩ := h.shape
  have hq := (p.first.deriv.eval hy).mul ((p.second.eval hy).pow 5)
  rw [(p.root w.root hy).2.2.2] at hq
  convert hq.mul hr using 1
  rw [← h.clock]; field_simp [h.unit]

theorem phase_equal (hd : d₀ ≠ 0)
    (h₀ : Red A (J/(17*d₀^17)) ξ) (h : Red A (J/(17*d^17)) ξ)
    (hn : ξ ≠ 0) (hd' : d ≠ 0) : Red A (d/d₀) 1 := by
  have hr : Red A ((d/d₀)^17) 1 :=
    h₀.solve h hn (by field_simp) (mul_one _)
  obtain ⟨y,hy,he⟩ := hr.root (by decide : 0 < 17)
  let : _root_.Fact (Nat.Prime 17) := ⟨by decide⟩
  have hz : (y-1)^17 = 0 := by rw [sub_pow_char,one_pow,he,sub_self]
  rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)] at hy

theorem Local.record (h : Local T M D B J z d σ) (p : Projection A T M S N)
    (hy : Red A z y) (hm : Packed.monicVal (169*θ) Conjugate.terms = 0)
    (ht : Red A θ 7) (hn : θ ≠ value σ 257) (hd : d₀ ≠ 0)
    (h₀ : Red A (J/(17*d₀^17)) ((N.coeff 2-S.coeff 2)^17*7))
    (hu : Red A (a*d₀) ξ)
    (hD : RedPoly A (C a*D) Y) (hB : RedPoly A (C (a*(8*d₀^4)⁻¹)*B) Z) :
    Record S N Y Z ξ y := by
  have hr := phase_equal hd h₀ (h.phase p hy hm ht hn)
    (mul_ne_zero (pow_ne_zero 17 p.distinct) (number_ne (by decide))) h.unit
  obtain ⟨hx,h₁,_⟩ := Conjugate.marks hm ht hn h.frame h.same
  have he := hu.mul hr
  rw [mul_one,show a*d₀*(d/d₀) = a*d by field_simp] at he
  have hk : Red A ((8*d₀^4)⁻¹*(M.eval z*d^4*value σ 257)) (N.eval y) := by
    have hg := ((p.second.eval hy).mul (hr.pow 4)).mul
      (hx.mul ((Red.ofNat A 8).inv (number_ne (by decide))))
    rw [mul_inv_cancel₀ (number_ne (by decide) : (8:ResidueField A) ≠ 0),one_pow,
      mul_one,mul_one] at hg
    convert hg using 1
    field_simp
  obtain ⟨g,h',w,u,t,b,c,f⟩ := h.shape
  obtain ⟨_,_,hN,hc⟩ := p.root w.root hy
  obtain ⟨ε,i,j,q,_,hi,hj⟩ := p.chart w hy
  refine ⟨hN,hc,?_,?_,ε,i,j,?_⟩
  · rw [show -2*ξ*N.eval y = N.eval y*ξ*(-2) by ring]
    exact (hD.eval hy).eq (((p.second.eval hy).mul he).mul h₁) (by
      rw [Polynomial.eval_mul,eval_C,h.first]; ring)
  · exact (hB.eval hy).eq (he.mul hk) (by
      rw [Polynomial.eval_mul,eval_C,h.fifth]; ring)
  exact ⟨q,(f.scale a ((8*d₀^4)⁻¹)).reduce p.second hD hB hy hi hj hk hN⟩

end J2.Seven348.Triple
