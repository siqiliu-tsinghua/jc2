module

public import J2.Wide378.Levels

/-! # A quadratic weight annihilating the degree-twenty moment -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

namespace Column
variable (h : Column k P Q f J)
include h

theorem at_thirds (t : Table P Q R 72 108 1) (hp : Level (dir 3 2) P 72)
    (w : Table P (quadWeight (0:K)*Q) S 72 110 1) : entry S 20 71 = 0 := by
  have hg : Level (dir (↑(3:ℕ)) (↑(2:ℕ))) (quadWeight (0:K)) 2 := by
    simp only [quadWeight,map_zero,zero_mul,sub_zero]
    exact (bound_y K _).mul (bound_y K _)
  by_contra hn
  obtain ⟨z,l,r⟩ := t.weighted_pole w h.source (by decide)
    (L := 36) (H := 54) rfl rfl (by decide) (quad_level _) hg hp (by decide)
    (u := 1) rfl (by decide) (i := 20) (d := 19) rfl (l := 126) rfl
    (by decide) (by decide) (k := 36) rfl hn
  have := r.weight
  omega

theorem at_pair (t : Table P Q R 72 108 1) (hp : Level (dir 1 1) P 72)
    (ho : (faceCol (dir 1 1) ↑(72:ℕ) P).rootMultiplicity 0 = 36) :
    ∃ a : K, Value P (quadWeight a*Q) (2*k) 256 20 0 := by
  let g := faceCol (dir 1 1) ↑(72:ℕ) P
  have hd : g.natDegree = 72 := by simpa [g] using hp.faceCol_degree h.vertex (by decide) (by decide)
  have hn : g ≠ 0 := fun he => by rw [he,natDegree_zero] at hd; contradiction
  have ha : ∃ a : K, ∀ z : K, z ≠ 0 → 36 ≤ g.rootMultiplicity z → z = a := by
    by_cases hx : ∃ z : K, z ≠ 0 ∧ 36 ≤ g.rootMultiplicity z
    · obtain ⟨a,ha,he⟩ := hx
      refine ⟨a,fun z hz h₁ => ?_⟩
      by_contra hne
      have := three_orders hn hz hne ha.symm
      change g.rootMultiplicity 0 = 36 at ho
      omega
    exact ⟨0,fun z hz h₁ => (hx ⟨z,hz,h₁⟩).elim⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨S,hw⟩ := t.power_table (by decide : 0 < 1) (by decide) (by decide) (quad_level a)
  have he : entry S 20 (1*72-1) = 0 := by
    apply t.weighted_kill hw h.source (by decide) (L := 36) (H := 54) rfl rfl (by decide)
      (a := 1) (b := 1) (quad_level _) (quad_level _) t.first (by decide)
      (u := 0) rfl (by decide) (by decide) (d := 19) rfl (l := 19) rfl
      (by decide) (by decide) (k := 36) rfl
    refine .inr ⟨by decide,fun z => ?_⟩
    simp only [Nat.cast_one,Nat.cast_ofNat,mul_one,quad_face,eval_mul,eval_sub,eval_X,eval_C]
    change g.rootMultiplicity 0 = 36 at ho
    change g.rootMultiplicity z ≤ 36 ∧ (g.rootMultiplicity z = 36 → z*(z-a) = 0)
    by_cases hz : z = 0
    · simp [hz,ho]
    have := Cover.two_orders hn hz
    refine ⟨by omega,fun hl => ?_⟩
    rw [ha _ hz hl.ge,sub_self,mul_zero]
  rw [pow_one] at hw
  exact ⟨a,he ▸ h.read hw (i := 20) (by decide)⟩

theorem second_zero (hp : Level (dir 1 1) P 72) :
    ∃ U V a, Column k U V f J ∧ Value U (quadWeight a*V) (2*k) 256 20 0 := by
  obtain ⟨U,V,h,hp,he⟩ := h.levels hp
  obtain ⟨R,t⟩ := h.table hp
  rcases he with he|he
  · obtain ⟨S,w⟩ := t.power_table (by decide : 0 < 1) (by decide) (by decide)
      (quad_level (0:K))
    rw [pow_one] at w
    have hv := h.read w (i := 20) (by decide)
    rw [h.at_thirds t he w] at hv
    exact ⟨_,_,_,h,hv⟩
  obtain ⟨a,hv⟩ := h.at_pair t hp he
  exact ⟨_,_,_,h,hv⟩

end Column

end J2.Wide378
