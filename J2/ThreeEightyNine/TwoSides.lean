module

public import J2.ThreeEightyNine.TwoCentral
public import J2.ThreeEightyNine.TwoTerm
import J2.Cover.Mirror

/-! # A common quadratic correction at the two exterior points -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

/-- The two translated charts and their common constraints on a test. -/
def side (z c d : K) := subst (x K)
  (MvPolynomial.C z + MvPolynomial.C c*x K + MvPolynomial.C d*x K^2 + x K^3*y K)

def Sides (P : Plane K) (A c e : K) : Prop :=
  ∀ z : K, z^2 = A → ∃ d : K, e = c^2-2*z*d ∧
    Bound (inward 3 1) (subst (x K) (shiftY 2 d) (moved2 (left2 P) z c)) (-54)

def Raised (A c e : K) (l : ℕ) (G : Plane K) : Prop :=
  ∀ z d : K, z^2 = A → e = c^2-2*z*d → Van l (side z c d G)

namespace Twin

theorem sides (g : Twin P Q R T f J A 3) : ∃ c e, Sides P A c e := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq A (by decide : 0 < 2)
  obtain ⟨c,d,hd⟩ := g.depth₃ hz (g.site_initial (.inl rfl) hz).1
  refine ⟨c,c^2-2*z*d,?_⟩
  intro w hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hz.symm) with rfl|rfl
  · exact ⟨d,rfl,hd⟩
  refine ⟨-d,by ring,?_⟩
  have hm : mirror (left2 P) = left2 P := by
    rw [g.parity.mirror]; norm_num
  have he : mirror (subst (x K) (shiftY 2 d) (moved2 (left2 P) z c)) =
      subst (x K) (shiftY 2 (-d)) (moved2 (left2 P) (-z) c) := by
    have hh : mirror (subst (x K) (shiftY 2 d) (moved2 (left2 P) z c)) =
        subst (x K) (shiftY 2 (-d)) (moved2 (mirror (left2 P)) (-z) c) := by
      simp [Residue.mirror,moved2,shiftY,center,subst_subst]
      ring_nf
    rw [hh,hm]
  rw [← he]
  exact hd.subst (by simpa using (bound_x K (inward 3 1)).C_mul (-1))
    (by simpa using (bound_y K (inward 3 1)).C_mul (-1))

theorem vanish₃ (g : Twin P Q R T f J A 3) (hs : Sides P A c e) (hm : Covers P M)
    (ht : Tested P Q 2 G (723+i) v) (hi : i ≤ 10)
    (hg : Covered M i G) (hw : Raised A c e (i+1) G) : v = 0 := by
  by_contra hv
  have ht' : Sample (left2 P) (G*right2 Q) 66 3000 (723+i) v := ht
  obtain ⟨w,k,u,hk,he,hh,hu⟩ := ht'.pole (by decide) (by omega) hv
  by_cases hz : w = 0
  · subst w
    obtain rfl : k = 30 := by have := g.origin; omega
    simp only [center,map_zero,add_zero,subst_id] at hh
    exact g.central_zero hm hg hi hu hh
  obtain ⟨h₁,h₂⟩ := g.outer w hz (he.symm ▸ hk)
  obtain rfl : k = 18 := he.symm.trans h₂
  obtain ⟨d,hd,hp⟩ := hs w h₁
  have h := (hh.shift hk (by decide : 0 < 1) c).shift hk (by decide : 0 < 2) d
  rw [map_mul,map_mul,map_mul] at h
  have hw' := hw w d h₁ hd
  have hs' : side w c d G = zoom 3 1 (subst (x K) (shiftY 2 d) (moved2 G w c)) := by
    simp [side,zoom,shiftY,moved2,center,subst_subst]
    ring_nf
  rw [hs'] at hw'
  have := h.terminal_weight (k:=3) hu hk (((g.source.centered w).shear 1 c).shear 2 d)
    (by decide) (by omega) (by decide) (by decide) hp hw'
  omega

end Twin

end J2.ThreeEightyNine.Eights
