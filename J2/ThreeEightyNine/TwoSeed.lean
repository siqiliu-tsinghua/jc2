module

public import J2.ThreeEightyNine.TwoCut
public import J2.Moment.FactorWeight

/-! # Localizing the seed at each nonzero point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

namespace Region

theorem small (h : Region P 18) : Bound (inward 1 1) P (-18) :=
  h.cluster.safe (by decide) (by decide) (by decide +kernel)

theorem large (h : Region P 30) : Bound (inward 1 1) P (-30) :=
  h.cluster.safe (by decide) (by decide) (by decide +kernel)

theorem half (h : Region P 24) : Bound (inward 1 2) P (-24) :=
  h.cluster.safe (by decide) (by decide) (by decide +kernel)

end Region

def select2 (z : K) := (y K)^2*(y K + MvPolynomial.C z)^2

namespace Twin

theorem select (g : Twin P Q R T f J A n) (hz : z^2 = A) :
    Tested P Q 2 (select2 z) 723 (2*A*entry (T 2) 3 65) := by
  have h₂ := g.toThree.ray (j:=2) (i:=3) (l:=723) (by decide) (by decide)
  have h₃ := g.toThree.off_ray (j:=3) (l:=723) (by decide)
  have h₄ := g.toThree.ray (j:=4) (i:=4) (l:=723) (by decide) (by decide)
  rw [show entry (T 4) 4 65 = A*entry (T 2) 3 65 by simpa using g.boundary 1] at h₄
  have h := (h₄.add (h₃.scale (z+z))).add (h₂.scale (z^2))
  rw [show select2 z = y K^4+MvPolynomial.C (z+z)*y K^3+MvPolynomial.C (z^2)*y K^2 by
    simp only [select2,map_add,map_pow]; ring]
  convert h using 1
  rw [hz]
  ring

theorem site_initial (g : Twin P Q R T f J A n) (hn : n = 3 ∨ n = 4) (hz : z^2 = A) :
    (border (left2 P)).rootMultiplicity z = 6*n ∧
    ∃ v ≠ (0:K), Value (center z (left2 P)) (center z (select2 z * right2 Q)) (6*n)
      3000 723 v := by
  have hs : Sample (left2 P) (select2 z * right2 Q) 66 3000 723
      (2*A*entry (T 2) 3 65) := g.select hz
  obtain ⟨w,k,v,hk,he,hv,hv'⟩ := hs.pole (by decide) (by decide)
    (mul_ne_zero (mul_ne_zero (by norm_num) g.ne) g.toThree.seed)
  rw [map_mul] at hv
  have ht := g.centered hk he
  have hj := g.source.centered w
  obtain ⟨B,D,hw,hb,rfl⟩ := hv
  have hu : w ≠ 0 := by
    rintro rfl
    have hd : x K^2 ∣ zoom 1 1 (center (0:K) (select2 z)) := by
      unfold select2
      rw [map_mul,map_mul,map_pow,map_pow]
      apply dvd_mul_of_dvd_left
      simp [center,mul_pow,zoom]
    have h1 : Bound (inward 1 1) (center (0:K) (left2 P)) (-((1:ℤ)*k)) := by
      have := g.origin
      rcases hn with rfl|rfl
      · obtain rfl : k = 30 := by omega
        simpa using ht.large
      · obtain rfl : k = 18 := by omega
        simpa using ht.small
    have := g.origin
    have hf := hw.factor_weight hk hb (by decide) hv' hj (by omega) (by decide : 0 < 1)
      (by decide : 0 < 1) (by omega) h1 hd
    omega
  obtain ⟨hu',h6⟩ := g.outer w hu (he.symm ▸ hk)
  obtain rfl : k = 6*n := he.symm.trans h6
  have heq : w = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu'.trans hz.symm) with hw'|rfl
    · exact hw'
    have hd : x K^2 ∣ zoom 1 2 (center (-z) (select2 z)) := by
      unfold select2
      rw [map_mul,map_mul]
      apply dvd_mul_of_dvd_right
      simp [center,mul_pow,zoom]
    have h1 : Bound (inward 1 2) (center (-z) (left2 P)) (-((1:ℤ)*(↑(6*n:ℕ):ℤ))) := by
      rcases hn with rfl|rfl
      · exact weaken (k:=18) (a:=1) (b:=1) (u:=1) (v:=2) (by simpa using ht.small)
          (by decide) (by decide)
      · simpa using ht.half
    have hf := hw.factor_weight hk hb (by decide) hv' hj (by omega) (by decide : 0 < 1)
      (by decide : 0 < 2) (by omega) h1 hd
    omega
  subst w
  refine ⟨h6,_,hv',B,D,?_,hb,rfl⟩
  rwa [map_mul]

theorem initial (g : Twin P Q R T f J A n) (hn : n = 3 ∨ n = 4) (hz : z^2 = A) :
    ∃ v ≠ (0:K), Value (center z (left2 P)) (center z (select2 z * right2 Q)) (6*n)
      3000 723 v := (g.site_initial hn hz).2

end Twin

end J2.ThreeEightyNine.Eights
