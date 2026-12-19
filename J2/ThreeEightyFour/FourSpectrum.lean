module

public import J2.ThreeEightyFour.FourLight
public import J2.CommonRow.Select
import J2.TwoHundred.Seven.Reverse

/-! # Common spectrum at the reverse face of the cubic coordinate -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {m i j n p : ℕ}

open CommonRow

omit [IsAlgClosed K] in
theorem source_first (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    ∃ g, First (localJac 96 128 (reverseGrid 3 P) (reverseGrid 4 Q)) 198 g := by
  have hy := bound_y K (dir 3 11)
  have hx := bound_x K (dir 3 11)
  have h₁ := (hy.pow 3).C_mul a
  have h₂ := ((hx.pow 6).mul hy).C_mul b
  have h₃ := (hx.pow 9).C_mul c
  have hv : Bound (dir 3 11) (baseForm a b c) 33 :=
    ((h₁.add (h₂.mono (by decide))).add (h₃.mono (by decide))).add (hx.pow 11)
  have he : baseForm a b c = MvPolynomial.C a*(x K^0*y K^3)+MvPolynomial.C b*(x K^6*y K^1)+
      MvPolynomial.C c*(x K^9*y K^0)+MvPolynomial.C (1:K)*(x K^11*y K^0) := by simp [baseForm]
  have hg : border (reindex (dir 3 11) 33 1 (baseForm a b c)) = C a*X^3+1 := by
    simp only [he,map_add,reindex_xy]
    norm_num
  refine ⟨_,?_,_,source_eq hp hq hj,rfl⟩
  rw [reindex_int_mul,reindex_C_mul,show (99:ℤ) = ↑(3:ℕ)*33 by decide,hv.reindex_pow,
    map_mul,map_mul,map_pow,hg,border_C,map_intCast]
  have hn : C a*X^3+1 ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp at this
  exact mul_ne_zero (by norm_num) (mul_ne_zero (C_ne_zero.mpr hd) (pow_ne_zero _ hn))

theorem spectrum (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    ∃ F g, Expansion 3 4 F ∧ First (F 32 (reverseGrid 3 P) (reverseGrid 4 Q)) 198 g := by
  have hm := hp.reverse_monic
  have hn : MonicY (reverseGrid 4 Q) 16 := hq.monic.dir_invert hq.top (by decide)
  have h₁ := hm.border_monic
  have h₂ := hn.border_monic
  have hD := hm.border_degree
  have hr : RowRel 96 128 (border (reverseGrid 3 P)) (border (reverseGrid 4 Q)) := by
    have he := congrArg border (source_eq hp hq hj)
    rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by decide : 198 ≠ 0),zero_mul] at he
    rw [mul_comm (derivative _)] at he
    exact sub_eq_zero.mp he
  have ho (z : K) := hr.orders (by decide) h₁.ne_zero h₂.ne_zero (by omega) z
  obtain ⟨f,hf,hP⟩ := monic_pow_of_orders h₁ (by decide : 0 < 3) (fun z => by
    have := ho z; omega)
  have hQ : border (reverseGrid 4 Q) = f^4 := by
    apply eq_of_monic_of_dvd_of_natDegree_le (hf.pow 4) h₂
    · apply GD.dvd_of_orders (hf.pow 4).ne_zero
      intro w
      have hh := ho w
      rw [hP,order_pow hf.ne_zero] at hh
      rw [order_pow hf.ne_zero]
      omega
    rw [hP,natDegree_pow] at hD
    rw [natDegree_pow,hn.border_degree]
    omega
  have hz : f.rootMultiplicity 0 = 1 := by
    have hle := hp.light 0
    have hl := hp.grid_coeff (coeff_natTrailingDegree_ne_zero.mpr h₁.ne_zero)
    have hz : (border (reverseGrid 3 P)).natTrailingDegree =
        (border (reverseGrid 3 P)).rootMultiplicity 0 := by
      rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X]
    rw [hz,hP,order_pow hf.ne_zero] at hl
    rw [hP,order_pow hf.ne_zero] at hle
    omega
  have h : Normalized 3 4 32 198 (reverseGrid 3 P) (reverseGrid 4 Q) f :=
    ⟨by decide,by decide,by decide,hf.ne_zero,hP,hQ,source_first hp hq hd hj⟩
  exact h.select_simple (by decide) (by decide) (by decide) hz

variable {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem transfer (hp : Table P 3) (hq : Table Q 4) (h : Expansion 3 4 F) :
    Bound (dir 3 11) (F 4 P Q) 528 ∧
    reindex (dir 3 11) 528 1 (F 4 P Q) = F 32 (reverseGrid 3 P) (reverseGrid 4 Q) := by
  have hP : Bound (dir 3 11) P 132 := hp.top
  have hQ : Bound (dir 3 11) Q 176 := hq.top
  induction h with
  | base =>
    refine ⟨(hQ.pow 3).sub (hP.pow 4),?_⟩
    dsimp only
    rw [map_sub,show (528:ℤ) = ↑(3:ℕ)*176 by decide,hQ.reindex_pow,
      show (↑(3:ℕ):ℤ)*176 = ↑(4:ℕ)*132 by decide,hP.reindex_pow]
    rfl
  | @sub G u v k e hk hw α ih =>
    have hl : Bound (dir 3 11) (x K^(k*4)) (44*k) := by
      apply ((bound_x K _).pow _).mono
      rw [dir_zero]; omega
    have hm := (hP.pow u).mul (hQ.pow v)
    have hh : (44:ℤ)*k+(↑u*132+↑v*176) = 528 := by omega
    refine ⟨ih.1.sub ((hl.mul hm).C_mul α |>.mono hh.le),?_⟩
    have ht : reindex (dir 3 11) (44*k) 1 (x K^(k*4)) = x K^(k*32) := by
      have he := reindex_xy (dir 3 11) (44*k) (k*4) 0 (1:K)
      simp only [map_one,pow_zero,mul_one,one_mul,dir_zero,dir_one,Nat.cast_zero,
        zero_mul,add_zero] at he
      rw [he]
      congr 1; omega
    dsimp only
    rw [map_sub,ih.2,reindex_C_mul,← hh,hl.reindex_mul hm,ht,
      (hP.pow u).reindex_mul (hQ.pow v),hP.reindex_pow,hQ.reindex_pow]
    rfl

theorem cutoff (hp : Table P 3) (hq : Table Q 4) (hd : d ≠ 0)
    (hj : localJac 12 16 P Q = MvPolynomial.C d*baseForm a b c^3) :
    ∃ F, Expansion 3 4 F ∧ Bound (dir 3 11) (F 4 P Q) 330 := by
  obtain ⟨F,g,hF,hs⟩ := spectrum hp hq hd hj
  obtain ⟨ht,he⟩ := transfer hp hq hF
  refine ⟨F,hF,?_⟩
  intro n hn
  have h₁ := ht _ hn
  let i := (528-wt (dir 3 11) n).toNat
  have hh : entry (F 32 (reverseGrid 3 P) (reverseGrid 4 Q)) i (n 1) ≠ 0 := by
    rw [← he,ht.dir_entry (i := n 0) (by decide) (by unfold i; rw [wt_dir] at h₁ ⊢; omega)]
    rw [entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hn
  have := hs.min hh
  unfold i at this
  omega

end J2.ThreeEightyFour.FourOrbit
