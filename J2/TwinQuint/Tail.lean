module

public import J2.TwinQuint.Square
public import Mathlib.Tactic.ComputeDegree

/-! # The four highest remainder equations for the five-halves power -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

def approx (L W : K[X]) :=
  128*L^8+320*L^6*W+240*L^4*W^2+40*L^2*W^3-5*W^4

def rest (L W B : K[X]) := 128*B-128*L^5-320*L^3*W-240*L*W^2

private theorem top (hl : L.Monic) (hd : L.natDegree = 5) (hw : W.natDegree ≤ 4)
    (hb : B.Monic) (he : B.natDegree = 25) :
    40 ≤ (128*(L^3*B)+approx L W).natDegree := by
  have hk : (L^3*B).natDegree = 40 := by
    rw [(hl.pow _).natDegree_mul hb,natDegree_pow,hd,he]
  have h₁ : (L^3*B).coeff 40 = 1 := by rw [← hk,((hl.pow 3).mul hb).coeff_natDegree]
  have h₂ : (L^8).coeff 40 = 1 := by
    rw [← show (L^8).natDegree = 40 by rw [natDegree_pow,hd],(hl.pow 8).coeff_natDegree]
  let T := 320*L^6*W+240*L^4*W^2+40*L^2*W^3-5*W^4
  have ht : T.natDegree ≤ 34 := by unfold T;compute_degree;omega
  have hu : approx L W = 128*L^8 + T := by unfold approx T;ring
  apply le_natDegree_of_ne_zero
  rw [hu,coeff_add,coeff_add,coeff_ofNat_mul,coeff_ofNat_mul,h₁,h₂,
    coeff_eq_zero_of_natDegree_lt (ht.trans_lt (by decide : 34 < 40))]
  norm_num

private theorem drop (hl : L.Monic) (hd : L.natDegree = 5) (hw : W.natDegree ≤ 4)
    (hb : B.Monic) (he : B.natDegree = 25) (hr : (B^2-A^5).natDegree = 16)
    (ha : A = L^2+W) :
    (128*(L^3*B)-approx L W).natDegree ≤ 10 := by
  have hu := top hl hd hw hb he
  have ht : ((128*(L^3*B)-approx L W)*(128*(L^3*B)+approx L W)).natDegree ≤ 50 := by
    rw [show (128*(L^3*B)-approx L W)*(128*(L^3*B)+approx L W) =
      16384*L^6*(B^2-A^5)+384*L^6*W^5+800*L^4*W^6+400*L^2*W^7-25*W^8 by
        rw [ha,approx];ring]
    generalize B^2-A^5 = F at hr ⊢
    compute_degree;omega
  by_cases hz : 128*(L^3*B)-approx L W = 0
  · simp [hz]
  rw [natDegree_mul hz (ne_zero_of_natDegree_gt (lt_of_lt_of_le (by decide : 0 < 40) hu))] at ht
  omega

theorem tail (hl : L.Monic) (hd : L.natDegree = 5) (hw : W.natDegree ≤ 4)
    (hb : B.Monic) (he : B.natDegree = 25) (hr : (B^2-A^5).natDegree = 16)
    (ha : A = L^2+W) :
    (rest L W B).natDegree ≤ 7 ∧
      (L^3*rest L W B-40*L^2*W^3+5*W^4).natDegree ≤ 10 := by
  have hv := drop hl hd hw hb he hr ha
  rw [show 128*(L^3*B)-approx L W = L^3*rest L W B-40*L^2*W^3+5*W^4 by
    unfold approx rest;ring] at hv
  refine ⟨?_,hv⟩
  have ht : (L^3*rest L W B).natDegree ≤ 22 := by
    have hh : (40*L^2*W^3-5*W^4).natDegree ≤ 22 := by compute_degree;omega
    have hc := (natDegree_add_le _ _).trans (max_le (hv.trans (by decide : 10 ≤ 22)) hh)
    convert hc using 2
    ring
  by_cases hz : rest L W B = 0
  · simp [hz]
  rw [natDegree_mul (pow_ne_zero _ hl.ne_zero) hz,natDegree_pow,hd] at ht
  omega

def quotient (W : K[X]) := C (W.coeff 4)⁻¹*W

def last (W N : K[X]) := C (5*W.coeff 4^3)⁻¹*N

theorem divided (hw : W.coeff 4 ≠ 0)
    (h : (L^3*N-40*L^2*W^3+5*W^4).natDegree ≤ 10) :
    (L^3*last W N-8*L^2*quotient W^3+C (W.coeff 4)*quotient W^4).natDegree ≤ 10 := by
  let m := W.coeff 4
  have hn : 5*m^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hw)
  have hq : C m*quotient W = W := by
    rw [quotient,← mul_assoc,← map_mul,mul_inv_cancel₀ hw,map_one,one_mul]
  have hl : C (5*m^3)*last W N = N := by
    rw [last,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  rw [← natDegree_C_mul hn]
  convert h using 2
  conv_rhs => rw [← hq,← hl]
  unfold m
  simp only [map_mul,map_ofNat,map_pow]
  ring

end J2.TwinQuint
