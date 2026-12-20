module

public import J2.ThreeEightyNine.TwoCover
public import J2.Residue.FactorValue

/-! # No contribution from the thirtyfold root for a covered test -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

namespace Twin

theorem central_point (g : Twin P Q R T f J A 3)
    (hk : 0 < k) (hl : k ≤ 30) (ho : (border (central P)).rootMultiplicity z = k)
    (hN : 825 ≤ n) (hv : v ≠ 0)
    (h : Value (center z (central P)) (G*center z (zoom 1 1 (right2 Q))) k n 752 v)
    (hg : ∀ i j : ℕ, i*k ≤ j*24 → x K^(i*(k/12)) ∣ zoom i j G) : False := by
  have hs : Source (central P) (zoom 1 1 (right2 Q)) 24 774 (-4) :=
    g.source.change (by decide) (by decide : 1*30 ≤ 1*54) g.central_region.large
  have hj := hs.centered z
  have hd : 6 ∣ k := ho ▸ g.central_orders z
  have ht := row_center_starts (P:=central P) (by
    intro he; have := g.central_degree; rw [he,natDegree_zero] at this; omega) ho
  obtain ⟨a,b,ha,hb,he,hp,hw⟩ := slope ht hk (by decide : 0 < 24)
  have hc : (-4:ℤ)*k ≤ 24 := by omega
  have h₁ : (b:ℤ)*24 ≤ (b*(2:ℤ)-↑(a*(k/12)))*k := by
    obtain ⟨U,W,hu,hu',rfl⟩ := h
    exact hu.factor_weight hk hu' (by omega) hv hj hc ha hb he hp (hg a b he)
  obtain ⟨hs',hb'⟩ := Central.first_limit hk hl hd ha hb h₁
  obtain ⟨hcop,hw'⟩ := hw hs'
  obtain ⟨he',hcap⟩ := g.central_cut hk ht ha hb' hcop hs' hp hw'
  have hx : b*752+a*(k-1)+2*(b*24-a*k) < b*801 := by
    rw [Nat.mul_sub]; omega
  have hy : a*k+b*801 ≤ b*n := by
    have := Nat.mul_le_mul_left b hN; omega
  obtain ⟨w,l,u,hl',_,hw,hu,hw'⟩ := h.at_child hv hk ha hb
    hp ((Nat.le_add_right _ _).trans_lt hx) hy
  have ht' := hcap w
  dsimp only at ht'
  rw [hw] at ht'
  rw [map_mul,map_mul] at hw'
  have hs₂ := (hj.change (by decide) he hp).centered w
  have hc₂ : ((b:ℤ)*(-4)-a)*l ≤ ↑(b*24-a*k:ℕ) :=
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)).trans (by omega)
  refine Central.impossible hk hl hd ha hb h₁ hcop he' ht'.1 ht'.2
    (hw'.factor hu hl' hs₂ hc₂ hx ?_)
  simpa [center] using map_dvd (center w) (hg a b he)

theorem central_zero (g : Twin P Q R T f J A 3) {M : K[X]}
    (hm : Covers P M) (hg : Covered M i G) (hi : i ≤ 10) (hv : v ≠ 0)
    (h : Value (left2 P) (G * right2 Q) 30 3000 (723+i) v) : False := by
  obtain ⟨U,V,he⟩ := hg
  obtain ⟨B,W,hb,hb',rfl⟩ := h
  obtain ⟨l,N,S,hl,hN,_,hp,hs⟩ := hb.gain (by decide) hb'
    (by omega) hv (by decide : 0 < 1) (by decide : 0 < 1)
    (by decide : 1*30 ≤ 1*54) g.central_region.large he
  obtain rfl : l = 752 := by omega
  obtain ⟨w,k,Z,L,hk,hl',ho,hw,hw',hu⟩ := hp.pole (by decide) (by omega) hs
  rw [map_mul] at hw
  refine g.central_point hk hl' ho (by omega) hu ⟨Z,L,hw,hw',rfl⟩ ?_
  intro a b hab
  apply cover_order _ hab
  exact ho ▸ hm w

end Twin

end J2.ThreeEightyNine.Eights
