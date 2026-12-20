module

public import J2.ThreeEightyNine.EightScale
public import J2.Eightfold.InverseSums

/-! # The sixth power of the cubic has nonzero second moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open Eightfold

namespace Three

omit [IsAlgClosed K] in
private theorem label_sum {k l : K} (hk : k^2-3*k+3 = 0) (hl : l^2-3*l+3 = 0) :
    27-5*(2*k+l) ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (show (l-k)*(l+k-3) = 0 by linear_combination hl-hk) with he|he
  · have he' : k = 9/5 := by linear_combination -h/15-he/3
    rw [he'] at hk
    norm_num at hk
  · have he' : k = 12/5 := by linear_combination -h/5-he
    rw [he'] at hk
    norm_num at hk

omit [CharZero K] [IsAlgClosed K] in
theorem sixth_eval {u v w : K} (hf : F = (X-C u)*((X-C v)*(X-C w))) :
    (numer T F 2).eval u =
      row T 5 (F^6*((X-C v)*(X-C w))) := by
  unfold numer
  rw [show F^(1+3*2) = (X-C u)*(F^6*((X-C v)*(X-C w))) by
    rw [show 1+3*2 = 6+1 by decide,pow_succ,mul_left_comm,← hf],
    Moment.numerator_eval]

omit [CharZero K] [IsAlgClosed K] in
private theorem sixth_sum {u v w : K} (hf : F = (X-C u)*((X-C v)*(X-C w)))
    (hz : row T 5 (F^6) = 0) :
    (v-w)*(numer T F 2).eval u - (u-w)*(numer T F 2).eval v +
      (u-v)*(numer T F 2).eval w = 0 := by
  rw [sixth_eval hf,
    sixth_eval (show F = (X-C v)*((X-C u)*(X-C w)) by rw [hf]; ring),
    sixth_eval (show F = (X-C w)*((X-C u)*(X-C v)) by rw [hf]; ring)]
  rw [← smul_eq_mul (v-w),← smul_eq_mul (u-w),← smul_eq_mul (u-v),
    ← map_smul,← map_smul,← map_smul,← map_sub,← map_add]
  simp only [smul_eq_C_mul]
  have hh : C (v-w)*(F^6*((X-C v)*(X-C w))) - C (u-w)*(F^6*((X-C u)*(X-C w))) +
      C (u-v)*(F^6*((X-C u)*(X-C v))) = C ((u-v)*(u-w)*(v-w))*F^6 := by
    simp only [map_sub,map_mul]
    generalize F^6 = G
    ring
  rw [hh,← smul_eq_C_mul,map_smul,hz,smul_zero]

/-- The coefficient at the sixth power of the cubic is a nonzero
weighted sum of the three second-order leading polar coefficients. -/
theorem sixth (g : Three P Q R T f J p n) (h : Mother f F L W c) :
    row T 5 (F^6) ≠ 0 := by
  let m := entry (T 2) 3 65
  have hm : m ≠ 0 := g.seed
  have hs : ∀ z ∈ group f 8, ∃ k : K, k^2-3*k+3 = 0 ∧
      48*J*m*(numer T F 2).eval z = 13*m^7*(9-5*k)*(derivative F).eval z := by
    intro z hz
    obtain ⟨_,_,k,hk,ht,hv⟩ := g.polar h hz
    refine ⟨k,hk,?_⟩
    unfold m
    linear_combination 48*J*ht + k*hv - 39*(entry (T 2) 3 65)^7*(derivative F).eval z*hk
  choose! k hk using hs
  obtain ⟨u,v,w,hu,hv,hw,he,he'⟩ := repeated g.sites (fun z => 4-3*k z) (by
    intro z hz
    linear_combination 9*(hk z hz).1)
  have hf : F = (X-C u)*((X-C v)*(X-C w)) := by
    rw [h.roots,he]
    simp [ClockReduction.sites,hu,hv,hw]
  have hu' := hk u (by simp [he])
  have hv' := hk v (by simp [he])
  have hw' := hk w (by simp [he])
  intro hz
  have hh := sixth_sum hf hz
  have heq : k v = k u := by linear_combination he'/3
  have hn := label_sum hu'.1 hw'.1
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (13:K) ≠ 0)
    (pow_ne_zero 7 hm)) (sub_ne_zero.mpr hu)) (sub_ne_zero.mpr hv)) (sub_ne_zero.mpr hw)) hn
  have a := hu'.2
  have b := hv'.2
  have d := hw'.2
  rw [heq] at b
  have hd (z : K) : (derivative F).eval z =
      (z-v)*(z-w)+(z-u)*((z-w)+(z-v)) := by simp [hf,derivative_mul]
  rw [hd] at a b d
  linear_combination 48*J*m*hh - (v-w)*a + (u-w)*b - (u-v)*d

end Three

end J2.ThreeEightyNine.Eights
