module

public import J2.LongSeventeen.Positions
public import J2.LongSeventeen.Read

/-! # Two sharp moments determine both exterior centres -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Seventeen Residue

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}

structure Back (P Q : Plane K) : Prop where
  monic : MonicY P 48
  source : Source P Q 36 54 (-1)
  zero : (border P).rootMultiplicity 0 = 36

abbrev move (d a b : K) : Plane K →ₐ[K] Plane K :=
  (subst (x K) (shiftY 2 b)).comp ((subst (x K) (shiftY 1 a)).comp (center d))

structure Centers (P Q : Plane K) (d a b : K) : Prop extends Back P Q where
  dn : d ≠ 0
  small : (border P).rootMultiplicity d = 12
  large : Bound (inward 1 1) (center 0 P) (-36)
  depth : Bound (inward 3 1) (move d a b P) (-36)

variable [CharZero K] [IsAlgClosed K]

theorem Diagonal.tables (h : Diagonal P Q R H J) :
    ∃ M, Moments 24 1 P Q M ∧ Values P Q M ∧
      Level (dir 1 1) Q 72 ∧ Back (invert 1 48 P) (invert 1 72 Q) := by
  have hp : Level (dir 1 1) P 48 := h.frame.level
  have hq : Level (dir 1 1) Q 72 :=
    h.toColumn.guide (by decide : 0 < 1) (by decide) h.frame.level
  obtain ⟨S,hs⟩ := table h.table.monic (by decide) (by decide : 0 < 1) hp hq
  have g : Column 24 1 P Q S H J :=
    ⟨h.toFace.withTable hs,h.root,h.light,h.multiple⟩
  obtain ⟨M,hm⟩ := g.moments (by decide)
  exact ⟨M,hm,g.values hm,hq,hs.monic.invert hs.first,hs.source h.source (by decide) rfl rfl,
    (congrArg (rootMultiplicity (0:K)) h.frame.border_eq).trans h.origin⟩

namespace Back

variable (h : Back P Q)
include h

theorem origin (r : Row P Q 1 19 (M 6)) (hn : M 6 0 ≠ 0) :
    Bound (inward 1 1) (center 0 P) (-36) := by
  have hr := r 0
  simp only [pow_zero,one_mul] at hr
  obtain ⟨z,k,u,hk,he,⟨B,R,ht,hb,rfl⟩,hu⟩ := hr.pole (by decide) hn
  have hs := h.source.centered z
  have hw := ht.weight hk hb (by decide) hu hs (by omega)
  have hz : z = 0 := by
    by_contra hi
    have hh := Cover.two_orders h.monic.border_ne hi
    rw [h.monic.border_degree,he,h.zero] at hh
    omega
  subst z
  rw [h.zero] at he
  subst k
  exact ht.sharp (by decide) hb (by decide) hu hs (by decide) (by decide) (by decide)

theorem centers (r : Row P Q 1 19 (M 6)) (s : Row P Q 1 18 (M 7))
    (hn : M 6 0 ≠ 0) (hn' : M 7 3 ≠ 0) : ∃ d a b : K, Centers P Q d a b := by
  have hp := h.origin r hn
  have hr := s 3
  rw [mul_one] at hr
  obtain ⟨z,k,u,hk,he,hv,hu⟩ := hr.pole (by decide) hn'
  rw [map_mul] at hv
  have hz : z ≠ 0 := by
    rintro rfl
    rw [h.zero] at he
    subst k
    have h₀ := hv.terminal_weight hu (by decide) (h.source.centered 0) (by decide) (by decide)
      (by decide : 0 < 1) rfl hp (n := 3) (by
        simpa using zoom_y (u := 1) (v := 1) (dvd_refl (y K^3)))
    omega
  have hs := (h.source.centered z).multiple (center z (y K^3))
  have ht : 12 = k := by
    have hh := Cover.two_orders h.monic.border_ne hz
    rw [h.monic.border_degree,he,h.zero] at hh
    obtain ⟨B,R,g,hb,rfl⟩ := hv
    have hw := g.power_weight hk hb (by decide) hu hs (by omega)
    omega
  subst ht
  have h₁ : Bound (inward 1 1) (center z P) (-12) := by
    obtain ⟨B,R,g,hb,rfl⟩ := hv
    exact g.power_sharp hk hb (by decide) hu hs (by decide) (by decide) (by decide)
  obtain ⟨a,h₂⟩ := hv.raise hu hk hs (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide) h₁
  have hv' := hv.shift hk (by decide : 0 < 1) a
  rw [map_mul] at hv'
  have hs' := ((h.source.centered z).shear 1 a).multiple
    (subst (x K) (shiftY 1 a) (center z (y K^3)))
  obtain ⟨b,h₃⟩ := hv'.raise hu hk hs' (by decide) (by decide) (by decide)
    (by decide : 0 < 2) (by decide) h₂
  exact ⟨z,a,b,h,hz,he,hp,h₃⟩

end Back

end J2.LongSeventeen
