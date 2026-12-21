module

public import J2.Pair400.Tangent

/-! # 同一首修正的两种射影约化 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {E : Type*} [Field E] {A : ValuationSubring K} {P Q R S : Polynomial A}
    {φ : A →+* E}

def raw {B : Type*} [CommRing B] (w u : B) (k : B[X]) :=
  C w*(26*k-6*(X*derivative k)) + X*(C u*(117*k-26*(X*derivative k)))

theorem raw_map {B : Type*} [CommRing B] (ψ : B →+* K) (w u : B) (f : B[X]) :
    (raw w u f).map ψ = raw (ψ w) (ψ u) (f.map ψ) := by
  simp only [raw,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_ofNat,map_C,map_X,derivative_map]

abbrev tilt (w u : K) (k : K[X]) := beam (3/13) (9/2) w u k

theorem raw_K [CharZero K] (w u : K) (k : K[X]) :
    raw w u k = 26*tilt w u k := by
  have h₁ : 26*C (3/13:K) = 6 := by
    rw [← map_ofNat C 26,← map_mul,← map_ofNat C 6]
    congr 1; norm_num
  have h₂ : 26*C (9/2:K) = 117 := by
    rw [← map_ofNat C 26,← map_mul,← map_ofNat C 117]
    congr 1; norm_num
  unfold raw tilt beam GD.radial
  linear_combination C w*(X*derivative k)*h₁-X*C u*k*h₂

theorem raw_E [CharP K 31] (w u : K) (k : K[X]) : raw w u k = 26*signal w u k := by
  have hp : (31:K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 31
  simp only [raw,signal,beam,GD.radial,map_ofNat]
  linear_combination (4*C w*X*derivative k-13*X*C u*k)*hp

theorem tilt_scale (d w u : K) (k : K[X]) :
    tilt (d*w) (d*u) k = C d*tilt w u k := by
  rw [tilt,tilt,beam,beam,map_mul,map_mul]
  ring

theorem tilt_dilate (a w u : K) (k : K[X]) :
    Good.dilate a (tilt w u k) = tilt w (a*u) (Good.dilate a k) := by
  simp only [tilt,beam,GD.radial,map_add,map_mul,map_sub,Good.dilate_C,Good.dilate_X,
    Good.derivative_dilate]
  ring

theorem project3 [IsAlgClosed K] (φ : A →+* E) (u v : K) :
    ∃ w x y : A, A.subtype x = A.subtype w*u ∧ A.subtype y = A.subtype w*v ∧
      (φ w ≠ 0 ∨ φ x ≠ 0 ∨ φ y ≠ 0) := by
  let b : Fin 3 → K := ![1,u,v]
  obtain ⟨d,_,hd,j,hj⟩ := Good.weighted A b (fun _ => 1) (fun _ => Nat.one_pos)
    ⟨0,one_ne_zero⟩
  simp only [pow_one] at hd hj
  let z (i : Fin 3) : A := ⟨b i*d, hd i⟩
  have he (i : Fin 3) : A.subtype (z i) = d*b i := mul_comm ..
  have hn : φ (z j) ≠ 0 := by rw [show z j = 1 from Subtype.ext hj,map_one]; exact one_ne_zero
  refine ⟨z 0,z 1,z 2,?_,?_,?_⟩
  · rw [he,he,show b 0 = 1 from rfl,mul_one]; rfl
  · rw [he,he,show b 0 = 1 from rfl,mul_one]; rfl
  fin_cases j <;> tauto

theorem signal_unit [CharP K 31] (hv : l.coeff 0 = 1)
    (h : Agree 10 (signal 0 0 k) (signal 0 v l)) : v = 0 := by
  have hh := h.coeff (by decide : 0+1 < 10)
  rw [signal,signal,beam_succ,beam_succ,hv] at hh
  apply mul_right_cancel₀ (step_ne (K := K) (by decide : 0 < 9)).1
  linear_combination -hh

theorem tilt_reduce [IsAlgClosed K] [CharZero K] [CharP E 31] (φ : A →+* E)
    (z : A) (hQ : Q.coeff 0 = 1)
    (h : Agree 10 (tilt 1 u (P.map A.subtype)) (tilt (A.subtype z) v (Q.map A.subtype))) :
    ∃ w x y : E, (w ≠ 0 ∨ x ≠ 0) ∧
      Agree 10 (signal w x (P.map φ)) (signal (w*φ z) y (Q.map φ)) := by
  obtain ⟨w,x,y,hx,hy,hn⟩ := project3 φ u v
  have hr : Agree 10 (raw w x P) (raw (w*z) y Q) := by
    apply Agree.of_map A.subtype A.subtype_injective
    rw [raw_map,raw_map,hx,hy,map_mul,raw_K,raw_K,tilt_scale _ (A.subtype z),
      show tilt (A.subtype w) (A.subtype w*u) (P.map A.subtype) =
        C (A.subtype w)*tilt 1 u (P.map A.subtype) by rw [← tilt_scale,mul_one]]
    exact (Agree.refl _).mul ((Agree.refl _).mul h)
  have he := hr.map φ
  rw [raw_map,raw_map,map_mul,raw_E,raw_E,Agree,← mul_sub] at he
  have hp := small_ne (K := E) 26 (by decide) (by decide)
  have ht := (xpow_cancel (by simpa using hp : (26:E[X]).eval 0 ≠ 0)).mp he
  refine ⟨φ w,φ x,φ y,?_,ht⟩
  by_contra! hf
  rw [hf.1,hf.2,zero_mul] at ht
  exact (hn.resolve_left (not_ne_iff.mpr hf.1)).resolve_left (not_ne_iff.mpr hf.2)
    (signal_unit (by rw [coeff_map,hQ,map_one]) ht)

end J2.Pair400
