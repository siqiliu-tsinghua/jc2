module

public import J2.NineSixteen.Low
public import J2.Check.Local
public import J2.Local.Improve
public import J2.Residue.Unpad
public import J2.Double.Normalize

/-! # Normalization at the simple root and the shear in layer seven -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)
variable {t : Jet K}

structure Shape (P : Plane K) (e : ℕ) : Prop where
  bound : Bound ordinary P e
  parity : Congruent P 2 e
  lead : entry P 0 e ≠ 0

theorem Shape.scale (hp : Shape P e) (ha : a ≠ 0) : Shape (C a*P) e :=
  ⟨hp.bound.C_mul _,Cover.scaled hp.parity _,by rw [entry_scale]; exact mul_ne_zero ha hp.lead⟩

theorem Shape.missing (hp : Shape P e) (he : (i+j)%2 ≠ e%2) : entry P i j = 0 := by
  by_contra hn
  have hm := hp.parity _ (mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at hm
  exact he hm

theorem Low.scale (h : Low P t) (a : K) : Low (C a*P) t := by
  constructor <;> simp only [entry_scale,h.one,h.three,h.five] <;> ring

structure Model (P Q : Plane K) (t : Jet K) : Prop extends Low P t where
  left : Shape P 9
  right : Shape Q 16
  p : entry P 0 1 = 1
  q : entry Q 0 2 = 1
  zero : entry Q 0 0 = 0
  shear : entry Q 7 1 = 0
  last : t.e ≠ 0
  jac : localJac 9 16 P Q = C 2*move t^2

theorem first_row [CharZero K] (hp : Shape P 9) (hq : Shape Q 16) (hz : entry Q 0 0 = 0)
    (hj : localJac 9 16 P Q = C (-2*J)*move t^2) :
    entry P 0 1 * entry Q 0 2 = -J := by
  have hs : entry (move t^2) 0 2 = 1 := by
    simp [entry,← border_coeff,move]
  have he := congrArg (fun A => entry A 0 2) hj
  rw [entry_scale,hs,localJac,entry_sub,entry_mul,entry_mul] at he
  norm_num [Finset.sum_range_succ,Check.entry_radial,entry_dy,hz,
    hp.missing (i:=0) (j:=0) (by decide),hp.missing (i:=0) (j:=2) (by decide),
    hq.missing (i:=0) (j:=1) (by decide)] at he
  linear_combination he / 2

def cut (P Q : Plane K) := Q-C (entry Q 7 1)*(x K^7*P)

theorem cut_shape (hp : Shape P 9) (hq : Shape Q 16) : Shape (cut P Q) 16 := by
  refine ⟨hq.bound.sub ((((bound_x _ ordinary).pow 7).mul hp.bound).C_mul _),?_,?_⟩
  · have hx : Congruent (C (entry Q 7 1)*(x K^7*P)) 2 16 :=
      (congruent_C _ 2).mul (((congruent_X K 2 0).pow 7).mul hp.parity)
    intro i hi
    exact (Finset.mem_union.mp (support_sub _ _ _ hi)).elim (hq.parity i) (hx i)
  · rw [cut,entry_sub,entry_scale,entry_x_pow_mul (by decide),mul_zero,sub_zero]
    exact hq.lead

theorem cut_jac (P Q : Plane K) : localJac 9 16 P (cut P Q) = localJac 9 16 P Q := by
  have hw := localJac_pad (by decide : (9:ℤ) ≤ 16) 9 P P
  change localJac 9 16 P (x K^7*P) = x K^7*localJac 9 9 P P at hw
  rw [cut,localJac_sub,localJac_C_mul,hw,show localJac 9 9 P P = 0 by
    unfold localJac; ring,mul_zero,mul_zero,sub_zero]

theorem normalize [CharZero K] (hp : Shape P 9) (hq : Shape Q 16) (hz : entry Q 0 0 = 0)
    (hl : Low P t) (ht : t.e ≠ 0) (hn : J ≠ 0)
    (hj : localJac 9 16 P Q = C (-2*J)*move t^2) :
    ∃ U V, Model U V t := by
  have he := first_row hp hq hz hj
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he.trans_ne (neg_ne_zero.mpr hn))
  let A := C (entry P 0 1)⁻¹*P
  let B := C (entry Q 0 2)⁻¹*Q
  have hA := hp.scale (inv_ne_zero ha)
  have hB := hq.scale (inv_ne_zero hb)
  have hu : entry A 0 1 = 1 := by unfold A; rw [entry_scale,inv_mul_cancel₀ ha]
  refine ⟨A,cut A B,hl.scale _,hA,cut_shape hA hB,hu,?_,?_,?_,ht,?_⟩
  · rw [cut,entry_sub,entry_scale _ (x K^7*A),entry_x_pow_mul (by decide),mul_zero,sub_zero]
    exact (entry_scale _ Q 0 2).trans (inv_mul_cancel₀ hb)
  · rw [cut,entry_sub,entry_scale _ (x K^7*A),entry_x_pow_mul (by decide),mul_zero,sub_zero]
    unfold B
    rw [entry_scale,hz,mul_zero]
  · rw [cut,entry_sub,entry_scale _ (x K^7*A),show entry (x K^7*A) 7 1 = entry A 0 1 from
      entry_pad A 0 1 7,hu,mul_one,sub_self]
  · rw [cut_jac]
    unfold A B
    rw [localJac_scale,hj,← mul_assoc,← map_mul,← mul_inv,he,
      show (-J)⁻¹ * (-2*J) = 2 by field_simp]

theorem Input.model [CharZero K] (h : Input P Q f J) :
    ∃ U V, Model U V (Jet.ofPoly f) := by
  refine normalize (P:=out (Jet.ofPoly f) 9 P) (Q:=out (Jet.ofPoly f) 16 Q)
    ⟨h.left.reduced h.arcP,shifted_congruent h.left.project_parity _,h.left.leading _⟩
    ⟨h.right.reduced h.arcQ,shifted_congruent h.right.project_parity _,h.right.leading _⟩
    (h.right.origin (by decide) _) (h.left.low_rows _) ?_ h.jn (h.source _)
  simpa [Jet.ofPoly,Polynomial.coeff_zero_eq_eval_zero] using h.nz

end J2.NineSixteen
