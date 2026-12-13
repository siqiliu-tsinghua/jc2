module

public import J2.Eleven.Shapes

/-! # Reduction to two explicit binomials over the residue field -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K}
open IsLocalRing

private theorem scale_shape {R : Type*} [CommRing R] [IsLocalRing R]
    {S : Type*} [Field S] (ι : ResidueField R →+* S) {F G : Polynomial R}
    {a : S} {i j : ℕ} (ha : a ≠ 0) (hi : (i:S) ≠ 0)
    (hf : F.map (ι.comp (residue R)) = Good.linear a ^ i)
    (hg : G.map (ι.comp (residue R)) = Good.linear a ^ j) :
    ∃ e : R, e ≠ 0 ∧
      (F.comp (C e*X)).map (residue R) = (1+X)^i ∧
      (G.comp (C e*X)).map (residue R) = (1+X)^j := by
  let φ := ι.comp (residue R)
  have hc := congrArg (fun p => coeff p 1) hf
  rw [coeff_map,coeff_linear,Nat.choose_one_right,pow_one] at hc
  change φ (F.coeff 1) = (i:S)*a at hc
  have hu : IsUnit (F.coeff 1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    exact mul_ne_zero hi ha (hc.symm.trans (by rw [show φ (F.coeff 1) =
      ι (residue R (F.coeff 1)) from rfl,h,map_zero]))
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  let e := (i:R)*b
  have he : a*φ e = 1 := by
    have hx := congrArg φ hb
    rw [map_mul,hc,map_one] at hx
    rw [show e = (i:R)*b from rfl,map_mul,map_natCast]
    linear_combination hx
  have single' (P : Polynomial R) (n : ℕ) (hp : P.map φ = Good.linear a ^ n) :
      (P.comp (C e*X)).map (residue R) = (1+X)^n := by
    apply Polynomial.map_injective ι ι.injective
    rw [Polynomial.map_map,Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,
      hp,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,map_X]
    change Good.dilate (φ e) (Good.linear a ^ n) = (1+X)^n
    rw [Good.linear,map_pow,map_add,map_one,map_mul,dilate_C,dilate_X,
      ← mul_assoc,← map_mul,he,map_one,one_mul]
  exact ⟨e,by intro h; simp [h] at he,single' F i hf,single' G j hg⟩

private theorem rescale (A : ValuationSubring K) {d : K} {F : Polynomial A}
    (hf : F.map A.subtype = Good.dilate d f) (e : A) :
    (F.comp (C e*X)).map A.subtype = Good.dilate (d*(e:K)) f := by
  rw [Polynomial.map_comp,hf,Polynomial.map_mul,map_C,map_X]
  change (f.comp (C d*X)).comp (C (e:K)*X) = f.comp (C (d*(e:K))*X)
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]

theorem Corner.normalized [CharZero K] [IsAlgClosed K] (h : Corner f g) :
    ∃ (A : ValuationSubring K) (d : K) (F G : Polynomial A), CharP (ResidueField A) 19 ∧
      d ≠ 0 ∧ F.map A.subtype = Good.dilate d f ∧ G.map A.subtype = Good.dilate d g ∧
      ((F.map (residue A) = (1+X)^2 ∧ G.map (residue A) = (1+X)^9) ∨
       (F.map (residue A) = (1+X)^7 ∧ G.map (residue A) = (1+X)^3)) := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 19)
  obtain ⟨d,F,G,L,hd,hF,hG,hm,n,hn,hh⟩ := h.integral A
  let S := AlgebraicClosure (ResidueField A)
  let ι := algebraMap (ResidueField A) S
  let φ := ι.comp (residue A)
  have hu (P : Polynomial A) (hp : P.coeff n = 1) : P.map φ ≠ 1 := by
    intro he
    have h' := congrArg (fun p => coeff p n) he
    simp [hp,coeff_one,hn] at h'
  have hnz : F.map φ ≠ 1 ∨ G.map φ ≠ 1 ∨ L.map φ ≠ 1 :=
    hh.imp (hu F) (Or.imp (hu G) (hu L))
  obtain ⟨a,ha,hh'⟩ := (hm.map φ).shapes hnz
  have hchar (i : ℕ) (hi : i%19 ≠ 0) : (i:S) ≠ 0 := by
    rw [← Nat.cast_zero (R := S),Ne,CharP.natCast_eq_natCast S 19]
    exact hi
  rcases hh' with ⟨hf,hg⟩|⟨hf,hg⟩
  · obtain ⟨e,he,hu,hv⟩ := scale_shape ι ha (hchar 2 (by decide)) hf hg
    exact ⟨A,_,_,_,hA,mul_ne_zero hd (show (e:K) ≠ 0 from fun h => he (Subtype.ext h)),
      rescale A hF e,rescale A hG e,.inl ⟨hu,hv⟩⟩
  · obtain ⟨e,he,hu,hv⟩ := scale_shape ι ha (hchar 7 (by decide)) hf hg
    exact ⟨A,_,_,_,hA,mul_ne_zero hd (show (e:K) ≠ 0 from fun h => he (Subtype.ext h)),
      rescale A hF e,rescale A hG e,.inr ⟨hu,hv⟩⟩

end J2.Eleven
