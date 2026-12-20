module

public import J2.ThreeEightyNine.FivePoint

/-! # Two successive changes of centre at each of the five poles -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {c d : K}

def move5 (z c d : K) : Plane K →ₐ[K] Plane K :=
  (subst (x K) (shiftY 2 d)).comp ((subst (x K) (shiftY 1 c)).comp (center z))

def chart (z c d : K) : Plane K →ₐ[K] Plane K := (zoom 3 1).comp (move5 z c d)

def Deep (P : Plane K) (z c d : K) : Prop :=
  Bound (inward 3 1) (move5 z c d (left5 P)) (-36)

namespace Five

theorem depth (g : Five P Q R T f J A) (hz : z^5 = A) : ∃ c d, Deep P z c d := by
  obtain ⟨v,hv,h⟩ := g.initial hz
  rw [map_mul] at h
  have hj := g.source.centered z
  have hb : Bound (inward 1 1) (center z (left5 P)) (-12) := by
    obtain ⟨B,D,hw,hb,rfl⟩ := h
    exact hw.power_sharp (by decide) hb (by decide) hv (hj.multiple _) (by decide)
      (by decide) (by decide)
  obtain ⟨c,hc⟩ := h.raise (k:=1) hv (by decide) (hj.multiple _) (by decide)
    (by decide) (by decide) (by decide) (by decide) hb
  have h' := h.shift (by decide) (by decide : 0 < 1) c
  rw [map_mul] at h'
  obtain ⟨d,hd⟩ := h'.raise (k:=2) hv (by decide) ((hj.shear 1 c).multiple _) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc
  exact ⟨c,d,hd⟩

theorem weight (g : Five P Q R T f J A) (hd : Deep P z c d)
    (h : Value (center z (left5 P)) (center z (G * right5 Q)) 12 3000 i v)
    (hv : v ≠ 0) (hi : i+72 < 3000) (hg : x K^j ∣ chart z c d G) : 1902+j ≤ i := by
  have hw := (h.shift (by decide) (by decide : 0 < 1) c).shift (by decide) (by decide : 0 < 2) d
  rw [map_mul,map_mul,map_mul] at hw
  have ht := hw.terminal_weight hv (by decide) (((g.source.centered z).shear 1 c).shear 2 d)
    (by decide) hi (by decide : 0 < 3) (by decide) hd hg
  omega

theorem short_zero (g : Five P Q R T f J A) (h : Tested P Q 5 G i v)
    (hi : i < 1905) (hj : i < 1902+j)
    (hf : ∀ z : K, z^5 = A → ∃ c d : K, Deep P z c d ∧ x K^j ∣ chart z c d G) :
    v = 0 := by
  by_contra hv
  have hs : Sample (left5 P) (G * right5 Q) 66 3000 i v := h
  obtain ⟨z,k,u,hk,he,hw,hu⟩ := hs.pole (by decide) (by omega) hv
  by_cases hz : z = 0
  · subst z
    rw [g.six] at he
    rw [map_mul] at hw
    obtain ⟨B,D,hw,hb,rfl⟩ := hw
    have ht := hw.power_weight hk hb (by omega) hu ((g.source.centered 0).multiple _) (by omega)
    subst k
    omega
  obtain ⟨hz',h12⟩ := g.outer z hz (he.symm ▸ hk)
  obtain rfl : k = 12 := he.symm.trans h12
  obtain ⟨c,d,hd,hg⟩ := hf z hz'
  exact hj.not_ge (g.weight hd hw hu (by omega) hg)

end Five

end J2.ThreeEightyNine.Eights
