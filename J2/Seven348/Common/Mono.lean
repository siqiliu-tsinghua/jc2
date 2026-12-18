module

public import J2.Seven348.Common.First
public import J2.Seven348.Common.Terminal

/-! # No excess width follows a full diagonal centre -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

omit [CharZero K] [IsAlgClosed K] in
theorem pure_order (h : PureRow w P 48 z) :
    (faceCol w (↑(48:ℕ)*w 1) P).rootMultiplicity z = 48 := by
  obtain ⟨u,hu,he⟩ := h
  rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ (X_sub_C_ne_zero z))),
    rootMultiplicity_C,zero_add,rootMultiplicity_X_sub_C_pow]

theorem mono (h : Pair P Q R f J) (hm : Mass f n)
    (ht : Top (dir 1 1) P 48)
    (ho : (faceCol (dir 1 1) 48 P).rootMultiplicity 0 = 48) :
    Bound (axis 0) P 8 := by
  by_contra hn
  have hu : ¬ Bound (axis 0) P (↑(0:ℕ)) := fun h => hn (h.mono (by decide))
  obtain ⟨v,L,hy,hx,hl,t,hd,hz⟩ := next_from_diagonal (m := 48) ht ho rfl hu
  rw [Nat.cast_zero,mul_zero,zero_add,Nat.cast_ofNat,mul_comm] at hl
  subst L
  have hv : v 0 < 5*v 1 := by
    by_contra! hs
    apply hn
    apply (guides h).2.cap (k := 5) (by decide) rfl
    intro d hd'
    have hh := t.bound d hd'
    rw [wt_pair] at hh
    rw [wt_dir,dir_one]
    apply le_of_mul_le_mul_right _ hy
    linear_combination hh+mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg (d 0))
  have hl : ¬ ∃ z, PureRow v P 48 z := by
    rintro ⟨z,hz'⟩
    have he := pure_order hz'
    change (faceCol v (48*v 1) P).rootMultiplicity z = 48 at he
    by_cases h0 : z = 0
    · subst z; omega
    have := (faceCol_gaps hy hx (48*v 1) P).order_bound h0
    omega
  obtain ⟨b,z,hb,hb',he,hh,hz'⟩ := first h (hy.trans hx) hy (by omega) t.bound hl
  have hb'' : 1 < b := by
    apply Int.ofNat_lt.mp
    apply lt_of_mul_lt_mul_right _ hy.le
    simpa only [Nat.cast_one,one_mul,← he] using hx
  have hb₅ : b < 5 := by
    apply Int.ofNat_lt.mp
    apply lt_of_mul_lt_mul_right _ hy.le
    simpa only [Nat.cast_ofNat,← he] using hv
  obtain rfl := hz' hb'' hb₅
  have hw (d : Exponent) : wt v d = v 1*wt (dir b 1) d := by
    rw [wt_pair,he,wt_dir]
    ring
  have heq : 48*v 1 = v 1*48 := mul_comm _ _
  have hf : faceCol v (48*v 1) P = faceCol (dir b 1) 48 P := by
    rw [faceCol,faceCol,rescale_face hy.ne' hw heq]
  rw [hf] at hh
  exact hn (terminal h hm hb hh (t.rescale hy hw heq) rfl)

end J2.Seven348.Common
