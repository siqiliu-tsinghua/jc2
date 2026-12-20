module

public import J2.ThreeNinetyEight.ElevenPivots
public import J2.Orbit363.Paired
public import J2.Cover.Recover

/-! # The phase of a residue in the fourfold chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363

omit [CharZero K] [IsAlgClosed K] in
theorem Input.characters (s : Input P Q B f J M) (hg : Four G 0) (j p : ℕ) :
    Cover.Character 3 4 22 P ∧ Cover.Character 3 4 (3*j+33) (y K^j*G^p*Q) := by
  refine ⟨s.gridP.character (by decide) (by decide) (by decide),?_⟩
  apply ((((four_y K).pow j).mul (hg.pow p)).mul s.gridQ).character (by decide) (by decide)
  push_cast
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Input.border_eq (s : Input P Q B f J M) (h : Piece P G H W 66 1024) :
    border H = f^2 :=
  h.border_of_degree (by decide) (s.monic.pow 2)
    (by rw [natDegree_pow,s.degree]) one_ne_zero (by rw [map_one,one_mul,s.first])

theorem Input.phase (s : Input P Q B f J M) (hg : Four G 0) (hi : i < 1024)
    (hm : Mark P Q (y K^j*G^p) i w) (hw : w ≠ 0) :
    22+i ≡ (3*j+33)+3 [MOD 4] := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide : 0 < 2)
  have hn : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have ht' : t^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,ht]; norm_num
  obtain ⟨A,R,hr,he⟩ := hm
  obtain ⟨hp,hq⟩ := s.characters hg j p
  have hu := hr.scale t (pow_ne_zero 3 hn) (inv_ne_zero (pow_ne_zero 22 hn))
    (t^(3*j+33))⁻¹
  rw [hp t ht',hq t ht'] at hu
  have hv := x_dvd_entry (hu.unique hr ((s.border_eq hu).trans (s.border_eq hr).symm)) hi (66-1)
  rw [entry_sub,sub_eq_zero,entry_dilate,he] at hv
  have hh := mul_right_cancel₀ hw (hv.trans (one_mul w).symm)
  have hx : t^(22+i) = t^((3*j+33)+3) := by
    rw [pow_add,pow_add]
    change (t^(3*j+33))⁻¹/((t^22)⁻¹*(t^3)^66)*(t^i*(t^3)^65) = 1 at hh
    rw [show (t^3)^66 = t^3*(t^3)^65 from pow_succ' _ 65] at hh
    field_simp at hh ⊢
    exact hh
  let u := Units.mk0 t hn
  have ho : orderOf u = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · intro h
      have hh := congrArg Units.val h
      simp only [Units.val_pow_eq_pow_val,Units.val_one,u,Units.val_mk0,pow_one,ht] at hh
      norm_num at hh
    exact Units.ext (by simpa [u] using ht')
  rw [← ho,← pow_eq_pow_iff_modEq]
  exact Units.ext (by simpa [u] using hx)

theorem Input.skew (s : Input P Q B f J M) (hg : Four G 0) : Skew P Q G := by
  intro j p v hp hm hn
  by_contra hv
  have hx := s.phase hg (by omega : 12+2*p < 1024) hm hv
  rw [Nat.modEq_iff_dvd] at hx
  push_cast at hx
  omega

end J2.ThreeNinetyEight.ExtraEleven
