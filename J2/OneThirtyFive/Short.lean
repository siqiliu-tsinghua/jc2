module

public import J2.OneThirtyFive.Cases
public import J2.Double.Boundary
public import J2.NinetyNine.EightEntry

/-! # The (24,9) crossing cannot lie below a horizontal row of length 36 -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {A b D c B k n a : ℕ} {z J : K} {f W : Polynomial K}

theorem Double.Principal.degree_strict (h : Double.Principal D c B k n P Q f W J)
    (hp : CornerBound (dir 1 a) P n (2*B)) (ha : 0 < a) (hn : 2*D < n) :
    W.natDegree < D := by
  by_contra! hd
  have hw : W ≠ 0 := by
    intro hh; rw [hh,Polynomial.natDegree_zero] at hd; exact h.dp.not_ge hd
  rw [CornerBound,wt_idx,dir_zero,dir_one,mul_one] at hp
  obtain ⟨z,l,hl,hm,_,ht⟩ := h.poly.direction h.pos hp (by decide)
    (by rw [h.top,mul_one]) hw h.source (by have := h.bound; omega)
    (by rw [one_mul]; have := Int.natCast_nonneg (2*B*a); rw [Nat.cast_mul] at this; omega)
    (by
      have h₀ : 0 ≤ (c:ℤ)*(2*B:ℕ) := by positivity
      rw [one_mul,one_mul,sub_mul,mul_comm (a:ℤ)]
      omega)
  rw [one_mul,one_mul] at ht
  have hh : (a:ℤ)+(↑(3*D:ℕ)-(↑(2*D:ℕ):ℤ)-W.natDegree) ≤ (a:ℤ) := by omega
  have ha' : (l:ℤ) ≤ (2*B:ℕ) := by omega
  have h₁ := mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg l)
  have h₂ := mul_le_mul_of_nonneg_left ha' (Nat.cast_pos.mpr ha : 0 < (a:ℤ)).le
  rw [mul_comm (a:ℤ) (↑(2*B:ℕ))] at h₂
  omega

namespace OneThirtyFive

theorem no_short_column (h : Double.Principal 3 2 9 8 n P Q f W J)
    (hp : CornerBound (dir 1 4) P n 18) (hn : 6 < n) : False := by
  have hd := h.degree_strict (a := 4) hp (by decide) hn
  obtain ⟨B,R,hr,hb,hw⟩ := h.poly.jet h.pos (by decide : 0 < 30)
  have hz (i : ℕ) (hi : 3 ≤ i) (hi' : i < 30) : entry R i 17 = 0 :=
    (hw i hi').trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hc : NinetyNine.Cluster 8 P Q R f J :=
    ⟨⟨B,hr,hb⟩,hz 4 (by decide) (by decide),h.monic,h.deg,h.root,h.first,h.second,h.jn,h.equation⟩
  exact hc.entry_three (hz 3 le_rfl (by decide))

theorem exclude24 (h : Branch P Q H z 45 2 3 24 9 3 1 3 2 8)
    (w : Normal P Q 2 3 A b) (he : A+b = 45) : False := by
  have h₁ := h.height_le w
  have h₂ := h.slope_le w
  have h₃ := h.height_dvd w
  have h₄ := h.height_eq w
  have hb : b = 9 := by
    by_contra h'
    have := h₄ (by omega)
    omega
  rw [hb,show A = 36 by omega] at w
  have hl : ∀ t : K, t ≠ 0 → (slice P 18).rootMultiplicity t < 18 := by
    apply h.light_others w
    intro F G t ht
    obtain ⟨_,_,_,_,_,_,_,hm,_,hw⟩ := ht.rigid (by decide : 135 ≤ 3*(36+9))
      (by decide : 3*(36+9) ≤ 139)
    rw [Sieve.to139] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with hw|hw|hw <;> cases hw <;> omega
  obtain ⟨U,V,f,W,J,g,hp⟩ := Double.principal_of_orders h w rfl
    (by have := h.col_zero; omega) (n := 24) (by decide) (.inr hl)
  exact no_short_column g hp (by decide)

end OneThirtyFive
end J2
