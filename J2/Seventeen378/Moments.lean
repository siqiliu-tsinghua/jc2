module

public import J2.Seventeen378.Position
public import J2.Seventeen.Proportions

/-! # The two nonzero moments constrain the exterior orders -/

@[expose] public section
noncomputable section
namespace J2.Seventeen378
open Polynomial
open scoped Classical

open Residue Seventeen

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {z J : K}
  {a b k : ℕ} {M : ℕ → ℕ → K}

variable [CharZero K] [IsAlgClosed K]
  (h : Column 33 4 P Q R H J) (w : Moments 33 4 P Q M) (hn : M 6 0 ≠ 0)
  (hn' : M 7 3 ≠ 0)

include h w hn hn' in
theorem one_or_half (r : Frame 33 P 1 b) (hb : b = 1 ∨ b = 2)
    (ho : (edge 33 P 1 b).rootMultiplicity 0 = 66-12*b) : False := by
  obtain ⟨z,k,hz⟩ := (w.sample 1 b 6 0).pole h r.level (by omega) (by omega)
    (by omega) (by decide) (by decide) hn
  have hw := hz.weight
  have hk := (r.hit hz).1
  have h0 : z = 0 := by
    by_contra he
    have := r.orbit he
    rcases hb with rfl|rfl <;> omega
  subst z
  have hl := hz.sharp (by omega) (by omega)
  obtain ⟨z,l,ht⟩ := (w.sample 1 b 7 3).pole h r.level (by omega) (by omega)
    (by omega) (by decide) (by decide) hn'
  have he := (r.hit ht).1
  have h1 : z = 0 := by
    by_contra h0
    have := r.orbit h0
    have := ht.weight
    rcases hb with rfl|rfl <;> omega
  subst z
  have hlk : l = k := he.symm.trans hk
  rw [hlk] at ht
  apply ht.kill (by decide : 0 < 1) (by decide : 0 < 1) (by omega)
    (by simpa using hl) (zoom_y (j := 3) (dvd_refl _))
  rcases hb with rfl|rfl <;> norm_num <;> omega

omit [CharZero K] [IsAlgClosed K] in
/-- Separation in the remaining forty-eightfold cluster cannot
occur before half depth. -/
theorem early_bound {u v : ℕ} (e : Early 96 4 48 u v 6) : v ≤ 2*u := by
  by_contra! hx
  have := (e.check hx (flag := false) (by decide +kernel)).1
  contradiction

set_option maxHeartbeats 600000 in
include h in
theorem thirds_kill {t : ℤ} {j : ℕ} (r : Frame 33 P 2 3)
    (ho : (edge 33 P 2 3).rootMultiplicity 0 = 48)
    (hv : Hit 33 P (y K^j) 2 3 t z k)
    (ht : (t = 3 ∧ j = 2) ∨ (t = 4 ∧ j = 4)) : False := by
  have he := (r.hit hv).1
  have hz : z = 0 := by
    by_contra hn
    have := r.orbit hn
    have := hv.weight
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  subst z
  have hk := he.symm.trans ho
  rw [hk] at hv
  have hc := r.cluster h (by decide) (by decide) ho (by decide) (Or.inl rfl)
  rcases hc.at_depth (by decide : 0 < 1) (by decide) with hx|⟨u,v,e,_,hp,hw⟩
  · apply hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by decide) hx
      (zoom_y (dvd_refl (y K^j)))
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hu := e.pos
  have hv' := e.below
  have hs := early_bound e
  obtain ⟨z,l,hl,hle,he,hq⟩ := hv.descend hu (hu.trans hv') e.height.le hp
    (zoom_y (dvd_refl (y K^j)))
  have hlt : l < 48 := lt_of_le_of_ne hle (fun hx => hw z (he.trans hx))
  have hi : (v:ℤ)*t-u-(u*j:ℕ) ≤ 2*v-u := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hn := hq.trans (mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg _))
  have hh := hn.trans_lt (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hlt) (by omega))
  omega

include h w hn in
theorem thirds (r : Frame 33 P 2 3)
    (ho : (edge 33 P 2 3).rootMultiplicity 0 < 66) : FlatValues M := by
  obtain ⟨z,k,hz⟩ := (w.sample 2 3 6 0).pole h r.level (by decide) (by decide) (by decide)
    (by decide) (by decide) hn
  have he := (r.hit hz).1
  have hw := hz.weight
  have hs : (edge 33 P 2 3).rootMultiplicity 0 = 48 := by
    by_cases h0 : z = 0
    · subst z; have := r.mass ho; omega
    have := r.orbit h0
    omega
  refine ⟨?_,?_,?_⟩
  · apply (w.sample 2 3 7 2).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 3) (by decide)
    exact fun _ _ hv => thirds_kill h r hs hv (.inl ⟨rfl,rfl⟩)
  · apply (w.sample 2 3 7 1).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    intro z k hv
    have := hv.weight
    have := (r.hit hv).2.2
    omega
  apply (w.sample 2 3 8 4).vanish h r.level (by decide) (by decide) (by decide)
    (by decide) (by decide) (t := 4) (by decide)
  exact fun _ _ hv => thirds_kill h r hs hv (.inr ⟨rfl,rfl⟩)

include h w in
theorem flat (hp : Position P) : FlatValues M := by
  obtain ⟨f,g,s,a⟩ := h.marked.site
  obtain ⟨h₆,h₇⟩ := (h.values w).nonzero a
  rcases hp with hl|⟨r,ho⟩|⟨r,ho⟩|⟨r,ho⟩|⟨r,ho⟩|⟨r,ho⟩|r|⟨a,b,r,hb,hl⟩
  · apply h.light_face w (a := 3) (b := 12) hl (by decide) (by decide) (by decide)
    intro z; omega
  · exact (one_or_half h w h₆ h₇ r (.inl rfl) ho).elim
  · exact (one_or_half h w h₆ h₇ r (.inr rfl) ho).elim
  · exact thirds h w h₆ r ho
  · obtain ⟨z,k,hz⟩ := (w.sample 3 4 6 0).pole h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) h₆
    have he := (r.hit hz).1
    have hw := hz.weight
    by_cases hs : z = 0
    · subst z; have := r.mass ho; omega
    have := r.orbit hs
    omega
  · obtain ⟨z,k,hz⟩ := (w.sample 4 7 6 0).pole h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) h₆
    have he := (r.hit hz).1
    have hw := hz.weight
    by_cases hs : z = 0
    · subst z; have := r.mass ho; omega
    have := r.orbit hs
    omega
  · apply h.light_face w r.level (by decide) (by decide) (by decide)
    intro z
    have := (order_le_degree _ z).trans_eq r.degree
    omega
  apply h.light_face w r.level r.ap (by omega) hl
  intro z
  have hm := mul_nonpos_of_nonpos_of_nonneg (show 3*(a:ℤ)-b ≤ 0 by omega)
    (Int.natCast_nonneg ((edge 33 P a b).rootMultiplicity z))
  omega

end J2.Seventeen378
