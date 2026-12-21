module

public import J2.Pair400.Flank
public import J2.Pair400.Compare

/-! # 物理前缀与归一化的两条修正项 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k₀ : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

variable {k l F G H I : K[X]}

theorem Match.flank (h : Match 3 a c (bend 3 P) f F H)
    (hb : Band 3 P) (he : Edge 3 P a c) (hd : ∃ D, Depth a D (bend 3 P))
    (ha : a ≠ 0) (hk : Jet 1 3 31 f k) : Flank P a c (C a*k) := by
  refine ⟨hb,he,hd,ha,by rw [eval_mul,eval_C,hk.value,mul_one],?_⟩
  have ht := hk.congr.symm.lower (show 10 ≤ 31 by decide)
  rw [pow_one] at ht
  rw [h.row0,mul_pow,← mul_assoc,← map_pow,← map_mul,← mul_sub]
  exact dvd_mul_of_dvd_right ht _

theorem Match.prefix (h : Match 3 a c P f F H)
    (ha : a ≠ 0) (hc : c ≠ 0) (he : x K^10 ∣ P-model c (C a*k) B (C b*l)) :
    Prefix a b F H k l B := by
  have hu := dv_slice he 1
  have hv := dv_slice he 2
  rw [slice_sub,h.row1,cube_rows] at hu
  rw [slice_sub,h.row2,cube_rows] at hv
  norm_num at hu hv
  constructor
  · apply (xpow_cancel (show (C (c*a^2)).eval 0 ≠ 0 by rw [eval_C]; positivity)).mp
    convert hu using 1
    simp only [map_mul,map_pow]
    ring
  apply (xpow_cancel (show (C (c*a)).eval 0 ≠ 0 by rw [eval_C]; positivity)).mp
  convert hv using 1
  simp only [map_mul]
  ring
theorem Band.aligned (h : Band r P) (k : Band r Q) (hp : Close P r a) (hq : Close Q r b)
    (he : reverseAt r P = Q) :
    ∃ c, c ≠ 0 ∧ Edge r P a c ∧ Edge r Q b c := by
  obtain ⟨c,hc,he₁⟩ := hp.edge
  obtain ⟨e,_,he₂⟩ := hq.edge
  have ht := h.same_top
  unfold reverseAt at he
  rw [he] at ht
  have hce := h.read_top he₁
  rw [ht,k.read_top he₂] at hce
  subst e
  exact ⟨c,hc,he₁,he₂⟩

structure Side (P Q : Plane K) (a J : K) : Prop where
  left : Band 3 P
  right : Band 4 Q
  cp : Close P 3 a
  cq : Close Q 4 a
  depth : ∃ D, Depth a D (bend 3 P)
  unit : a ≠ 0
  rows : Rows0 (bend 3 P) (bend 4 Q) J

theorem Side.data [CharZero K] (h : Side P Q a J) (hj : J ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hp : Edge 3 P a c) (hq : Edge 4 Q a e) :
    ∃ (w : K) (f g F G H I k : K[X]), J = c*e*a^7*w ∧ Angle a w f g F G H I ∧
      Match 3 a c (bend 3 P) f F H ∧ Jet 1 3 31 f k ∧ Flank P a c (C a*k) := by
  obtain ⟨f,F,H,hm⟩ := read (bend 3 P) 3 h.unit hc
  obtain ⟨g,G,I,hn⟩ := read (bend 4 Q) 4 h.unit he
  have ha := h.unit
  let w := J/(c*e*a^7)
  have hw : w ≠ 0 := by unfold w; positivity
  have hs : J = c*e*a^7*w := by unfold w; field_simp
  have hr := h.rows
  rw [hs] at hr
  have ht := h.left.angle h.right hp hq ha hc he hw hr hm hn
  have hf := ht.pure.f0
  rw [coeff_zero_eq_eval_zero] at hf
  obtain ⟨k,hk⟩ := jet_exists 1 31 (show 0 < 3 by decide) hf
  exact ⟨w,f,g,F,G,H,I,k,hs,ht,hm,hk,hm.flank h.left hp h.depth ha hk⟩

theorem Side.symmetry [CharZero K] [IsAlgClosed K]
    (h : Side P Q a J) (k : Side U V b J) (hj : J ≠ 0)
    (hp : reverseAt 3 P = U) (hq : reverseAt 4 Q = V) : P = U := by
  obtain ⟨c,hc,hc₁,hc₂⟩ := h.left.aligned k.left h.cp k.cp hp
  obtain ⟨e,he,he₁,he₂⟩ := h.right.aligned k.right h.cq k.cq hq
  obtain ⟨w,f,g,F,G,H,I,t,hw,ha,hm,ht,hs⟩ := h.data hj hc he hc₁ he₁
  obtain ⟨z,f',g',F',G',H',I',l,hz,hb,hn,hl,hr⟩ := k.data hj hc he hc₂ he₂
  obtain ⟨B,h₁,h₂⟩ := hs.both hr hp hc
  have hwz : a^7*w = b^7*z := by
    apply mul_left_cancel₀ (mul_ne_zero hc he)
    rw [← mul_assoc,← mul_assoc,← hw,← hz]
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Pair400.compare ha hb hwz ht hl
    (hm.prefix h.unit hc h₁) (hn.prefix k.unit hc h₂)
  apply h.left.eq_of_rows k.left hp
  intro i hi
  interval_cases i
  · exact hm.row0.trans hn.row0.symm
  · exact hm.row1.trans hn.row1.symm
  · exact hm.row2.trans hn.row2.symm

end J2.Pair400
