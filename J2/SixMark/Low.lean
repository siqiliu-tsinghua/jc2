module

public import J2.SixMark.Read
public import J2.LogBlock.AtZero

/-! # Reading the first four coefficients and the two companion coefficients -/

@[expose] public section
noncomputable section
namespace J2.SixMark
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w : R[X]}
variable {σ : ℕ → R} {z u v c k a b τ : R} {i j n : ℕ}

open GD

theorem coefficients (h : Stem (f*(1+C τ*X^5)) g w) :
    f.coeff 1 = 4*w.coeff 1 ∧
    f.coeff 2 = 4*w.coeff 2+6*w.coeff 1^2 ∧
    f.coeff 3 = 4*w.coeff 3+12*w.coeff 1*w.coeff 2+4*w.coeff 1^3 ∧
    f.coeff 4 = 4*w.coeff 4+12*w.coeff 1*w.coeff 3+6*w.coeff 2^2+
      12*w.coeff 1^2*w.coeff 2+w.coeff 1^4 := by
  have he : Agree 5 (f*(1+C τ*X^5)) f := by
    rw [Agree,mul_add,mul_one,add_sub_cancel_left,← mul_assoc]
    exact dvd_mul_left ..
  have hh := (h.fourth.lower (by decide : 5 ≤ 25)).trans he
  rw [show w^4 = w*w*(w*w) by ring] at hh
  rw [← hh.coeff (by decide : 1 < 5),← hh.coeff (by decide : 2 < 5),
    ← hh.coeff (by decide : 3 < 5),← hh.coeff (by decide : 4 < 5)]
  have aux (p : R[X]) (i : ℕ) : (p*p).coeff i =
      ∑ j ∈ Finset.range (i+1), p.coeff j*p.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*p.coeff j)]
  simp only [aux,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.unit]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem companion [CharP R 5] (h : Stem f g w) (hi : i ≤ 2) :
    g.coeff (i*5) = w.coeff i^5 := by
  rw [← h.fifth.coeff (by omega),← map_frobenius_expand,coeff_map,coeff_expand_mul (by decide)]
  rfl

theorem expand (h : Stem (f*(1+C τ*X^5)) g w) (hf : f.natDegree ≤ 6) :
    f = quart (w.coeff 1) (w.coeff 2) (w.coeff 3) (w.coeff 4) (f.coeff 5) (f.coeff 6) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficients h
  have h₀ := h.origins.1
  rw [coeff_zero_eq_eval_zero,eval_mul,eval_add,eval_one,eval_mul,eval_X_pow,
    zero_pow (by decide),mul_zero,add_zero,mul_one,← coeff_zero_eq_eval_zero] at h₀
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f (show f.natDegree < 7 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁,h₂,h₃,h₄,
    quart,map_one,pow_one,pow_zero,mul_one,zero_add]

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}

variable {W : Zoom 1 P s.G (5*s.u) U}

/-- The local origin block and the far five roots, keeping the original companion. -/
structure Frame (s : Setup O) (P V : O[X]) : Prop where
  monic : P.Monic
  six : P.natDegree = 6
  far : Pure 1 (5*s.u) V
  law : s.f = reflect 6 P*reflect 5 V

variable [CharZero K] [CharP (ResidueField O) 5]

theorem frame [IsAlgClosed K] (s : Setup O) (hf : s.f.map red = sparse 1 0) :
    ∃ P V U : O[X], Frame s P V ∧ Nonempty (Zoom 1 P s.G (5*s.u) U) := by
  have hs := s.stem.map red
  rw [hf] at hs
  have hF : s.F.map red = X^6*(X^5+C 1) := by
    rw [Setup.F,← reflect_map,hf,sparse,map_zero,zero_mul,add_zero,reflect_add,reflect_one,
      reflect_C_mul_X_pow,revAt_le (by decide),map_one]
    norm_num
    ring
  have hG : s.G.map red = X^14*1 := by
    rw [Setup.G,← reflect_map,hs.first.1,reflect_one,mul_one]
  have hc := (coprime_linear (A:=X^5+C (1:E)) (t:=0) (by simp)).symm
  rw [map_zero,sub_zero] at hc
  obtain ⟨P,A,V,B,U,H,hp,hq,hP,hA,hV,hB,ha,hb,_⟩ :=
    s.block.split (monic_X_pow _) (monic_X_pow _) (monic_X_pow_add_C _ (by decide))
      monic_one hF hG (by
        rw [product,pow_one,mul_one];exact hc.mul_left (hc.pow_left.mul_left hc.pow_left))
  have hu := eq_one_of_monic_natDegree_zero hb.second (by
    rw [← hb.second.natDegree_map red,hB,natDegree_one])
  rw [hu,mul_one] at hq
  subst A
  obtain ⟨hd,_,hz⟩ := ha.fixed hP hA s.low s.ne (by decide)
  have hv : Pure 1 (5*s.u) V := ⟨B,H,hV,hB,hb⟩
  refine ⟨P,V,U,⟨ha.first,hd,hv,?_⟩,hz⟩
  rw [← reflect_reflect (N:=11) (p:=s.f),← Setup.F,hp,show 11=6+5 by decide,
    reflect_mul _ _ hd.le hv.factor.2.1.le]

theorem Frame.view (h : Frame s P V) (φ : O →+* R) (hd : φ 5 = 0) :
    Stem ((reflect 6 P).map φ*(1+C (φ (V.coeff 0))*X^5)) (s.g.map φ) (s.w.map φ) := by
  have he := s.stem.map φ
  rw [h.law,Polynomial.map_mul,h.far.forward φ (by rw [map_mul,hd,zero_mul])] at he
  exact he

end J2.SixMark
