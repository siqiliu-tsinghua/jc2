module

public import J2.Single21.Regular
public import J2.ThreeEightyFour.AtlasChoices

/-! # A common terminal width for the terminal masses four integral terminal profiles -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open MvPolynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q U V H : Plane K}
    {n k l m e h : ℕ} {a b t z : K}

def count (h : ℕ) := 23-3*h

def Mode (h : ℕ) := h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 4

/-- The row before the final cut and the terminal one-third bound. -/
structure End (h e : ℕ) (P : Plane K) : Prop where
  upper : Bound (inward (A h) (B h)) P (-((A h:ℤ)*(e*24:ℕ)))
  endAt : ∃ R : Plane K, zoom (A h) (B h) P = x K^(A h*(e*24))*R ∧
    Starts R (e*count h) ∧ Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) R (-((↑(1:ℕ):ℤ)*(e*count h:ℕ)))


theorem flat
    (hp : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-((↑(1:ℕ):ℤ)*(e*24:ℕ))))
    (hr : Starts (centerFace (inward 1 1) (-((1:ℤ)*(e*24:ℕ))) 1 b P) (e*23))
    (hd : Bound (inward (↑(1:ℕ)) (↑(3:ℕ)))
      (centerFace (inward 1 1) (-((1:ℤ)*(e*24:ℕ))) 1 b P) (-((↑(1:ℕ):ℤ)*(e*23:ℕ)))) :
    End 0 e (move b P) := by
  have hz : zoom 1 1 (move b P) = center b (zoom 1 1 P) := by
    simp only [zoom,move,shiftY,center,subst_subst,subst_x,subst_y,map_add,map_mul,
      subst_C,pow_one]
    congr 2
    ring
  have ht : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-(↑(1*(e*24):ℕ):ℤ)) := by simpa using hp
  rw [zoom_eq ht,center,map_mul,map_pow,subst_x] at hz
  refine ⟨?_,_,?_,hr,hd⟩
  · simp only [A,B,mul_zero,zero_add]
    have hv : x K^(1*(e*24)) ∣ zoom 1 1 (move b P) := hz ▸ dvd_mul_right _ _
    simpa only [Nat.cast_mul] using Sixfold.weight hv (by decide)
  simpa [centerFace,A,B] using hz

theorem shifted (hp : Bound (inward (A h) (B h)) P (-((A h:ℤ)*(e*24:ℕ))))
    (hr : Starts (centerFace (inward (A h) (B h)) (-((A h:ℤ)*(e*24:ℕ))) 1 0 P) (e*count h))
    (hd : Bound (inward (↑(1:ℕ)) (↑(3:ℕ)))
      (centerFace (inward (A h) (B h)) (-((A h:ℤ)*(e*24:ℕ))) 1 0 P)
      (-((↑(1:ℕ):ℤ)*(e*count h:ℕ)))) : End h e P := by
  refine ⟨hp,_,?_,hr,hd⟩
  rw [← Nat.cast_mul] at hp
  rw [zoom_eq hp]
  simp [centerFace]

theorem End.cap (g : End h e P) (hm : Mode h) :
    Bound (inward 4 3) P (-(↑(95*e:ℕ):ℤ)) := by
  obtain ⟨R,he,_,hr⟩ := g.endAt
  have hh := Sixfold.combine he hr (by unfold B; omega) (by decide)
  intro t ht
  have := hh _ ht
  rw [wt_inward] at this ⊢
  rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A,B,count] at this <;> omega

structure Input (h : ℕ) (P Q : Plane K) (a b t J : K) : Prop where
  mode : Mode h
  an : a ≠ 0
  bn : b ≠ 0
  jn : J ≠ 0
  left : TwentyEightEnd.Side 4 1 64 b P
  right : TwentyEightEnd.Side 4 1 96 b Q
  start : Starts (center a P) 48
  first : End h 2 (move t (center a P))
  second : End h 3 (move t (center a Q))
  source : localJac 64 96 P Q = C J*x K^157

end J2.ThreeEightyFour.Atlas
