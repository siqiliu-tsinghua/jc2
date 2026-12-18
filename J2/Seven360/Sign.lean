module

public import J2.Seven360.Clock
public import J2.Seven348.Triple.Interpolation

/-! # Common reduction of the fourth angular amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Cleared Seven348.Triple
open Check Good IsLocalRing OneSixtyEight.Seven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {u d θ : K} {σ : ℕ → K}

structure Sign (T M : K[X]) (z J d a : K) (σ : ℕ → K) : Prop where
  root : T.eval z = 0
  unit : d ≠ 0
  frame : Frame σ
  same : value σ 257 = value σ 263
  clock : (derivative T).eval z*(M.eval z)^5*d^17*(value σ 101*value σ 197) = J
  fourth : a = M.eval z*d^4*value σ 257

theorem Grid.sign (c : Grid P Q Z s) (h : Sites b P Q f J s M) (hz : z ∈ s)
    (ha : entry (center z Z) 4 6 = (derivative (nodes s)).eval z^6*a) :
    ∃ d σ, Sign (nodes s) M z J d a σ := by
  let ε := (derivative (nodes s)).eval z
  have he : ε ≠ 0 := nodes_simple hz
  obtain ⟨w,σ,t⟩ := (c.site h hz rfl).normalize
  refine ⟨ε^2*w,σ,by rw [nodes_split hz]; simp,mul_ne_zero (pow_ne_zero _ he) t.dn,
    t.frame,t.same,?_,?_⟩
  · rw [← t.constant]
    unfold ε
    ring
  have ht := t.quotient 4 6 rfl
  rw [entry_scale,ha] at ht
  change (ε^7)⁻¹*(ε^6*a) = ε^7*M.eval z*w^4*value σ 257 at ht
  field_simp at ht
  linear_combination ht

variable {O : ValuationSubring K} {S N : Polynomial (ResidueField O)}
    {y : ResidueField O} [CharP (ResidueField O) 17]

omit [IsAlgClosed K] in
theorem Sign.phase (h : Sign A M z J d a σ) (p : Projection O A M S N)
    (hy : Red O z y) (hm : Packed.monicVal (169*θ) Conjugate.terms = 0)
    (ht : Red O θ 7) (hn : θ ≠ value σ 257) :
    Red O (J/(17*d^17)) ((N.coeff 2-S.coeff 2)^17*7) := by
  obtain ⟨_,_,hr⟩ := Conjugate.marks hm ht hn h.frame h.same
  have hq := (p.first.deriv.eval hy).mul ((p.second.eval hy).pow 5)
  rw [(p.root h.root hy).2.2.2] at hq
  convert hq.mul hr using 1
  rw [← h.clock]; field_simp [h.unit]

omit [IsAlgClosed K] in
theorem Sign.mark (h : Sign A M z J d a σ) (p : Projection O A M S N)
    (hy : Red O z y) (hm : Packed.monicVal (169*θ) Conjugate.terms = 0)
    (ht : Red O θ 7) (hn : θ ≠ value σ 257) (hu : u ≠ 0)
    (hu' : Red O (J/(17*u^17)) ((N.coeff 2-S.coeff 2)^17*7)) :
    Red O ((8*u^4)⁻¹*a) (N.eval y) := by
  have hd := phase_equal hu hu' (h.phase p hy hm ht hn)
    (mul_ne_zero (pow_ne_zero 17 p.distinct) (number_ne (by decide))) h.unit
  obtain ⟨hx,_,_⟩ := Conjugate.marks hm ht hn h.frame h.same
  have hh := ((p.second.eval hy).mul (hd.pow 4)).mul
    (hx.mul ((Red.ofNat O 8).inv (number_ne (by decide))))
  rw [mul_inv_cancel₀ (number_ne (by decide) : (8:ResidueField O) ≠ 0),one_pow,
    mul_one,mul_one] at hh
  convert hh using 1
  rw [h.fourth]
  field_simp

end J2.Seven360
