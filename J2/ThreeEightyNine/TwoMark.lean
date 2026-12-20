module

public import J2.ThreeEightyNine.TwoHalf
public import J2.Residue.Paired
public import J2.GD.Positive.Normalize

/-! # At depth 3/2 a marked point of multiplicity twelve reaches equality -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

open Cluster

abbrev focus2 (P : Plane K) := focus 3 2 24 P

theorem Region.exhaust (h : Region P 24) (hp : Bound (inward 3 2) P (-72))
    (hw : Wide (front P 24 3 2)) (hu : (border (focus2 P)).rootMultiplicity u = 12)
    (hz : (border (focus2 P)).rootMultiplicity z = k) (hk : 0 < k) :
    (k = 12 ∧ (z = u ∨ z = -u)) ∨ (k = 6 ∧ u = 0) := by
  have hp' : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) P (-((3:ℤ)*24)) := hp
  have ha := h.child_cap (i:=3) (j:=2) (by decide) (by decide) (by decide)
    (by decide) hp' hw z hz
  let D := col (front P 24 3 2)
  have hs := h.split (by decide) hw
  have hd : D.natDegree = 24 := hs.degree (by decide)
  have hn : D ≠ 0 := hs.col_ne (by decide)
  have hD : border (focus2 P) = D := hp'.border_reindex 1
  rw [hD] at hu hz
  have hs' : GD.Supported 2 24 D := by
    intro i hi
    obtain ⟨t,ht,h₁⟩ := profile_hit (i:=1) hi
    have ht' := inward_term (P:=P) (l:=24) (a:=3) (b:=2) ht
    unfold Nat.ModEq
    omega
  obtain ⟨W,hW⟩ := hs'.orbits (by decide) hn
  have hm := hW.total
  rw [hd] at hm
  by_cases he : z = u
  · subst z
    exact .inl ⟨hz.symm.trans hu,.inl rfl⟩
  by_cases h₀ : u = 0
  · subst u
    rw [hW.order he] at hz
    have := order_le_degree W (z^2)
    exact .inr ⟨by omega,rfl⟩
  rw [hW.order h₀] at hu
  have hl := order_le_degree W (u^2)
  have hz' : z ≠ 0 := by rintro rfl; omega
  rw [hW.order hz'] at hz
  have he' : z^2 = u^2 := by
    by_contra hn'
    have := Cover.two_orders hW.ne hn'
    omega
  rw [he'] at hz
  exact .inl ⟨hz.symm.trans hu,sq_eq_sq_iff_eq_or_eq_neg.mp he'⟩

abbrev marks (U : Plane K) (w d e : K) :=
  subst (x K) (shiftY 2 e) (subst (x K) (shiftY 1 d) (center w U))

theorem mark_depth (h : Value P (G*Q) 12 5000 1515 v) (hv : v ≠ 0)
    (hs : Source P Q 36 1548 (-9)) :
    ∃ d e : K, Bound (inward 3 1)
      (subst (x K) (shiftY 2 e) (subst (x K) (shiftY 1 d) P)) (-36) := by
  have hb : Bound (inward 1 1) P (-12) := by
    obtain ⟨B,D,hw,hd,rfl⟩ := h
    exact hw.power_sharp (by decide) hd (by decide) hv (hs.multiple G)
      (by decide) (by decide) (by decide)
  obtain ⟨d,hd⟩ := h.raise (k:=1) hv (by decide) (hs.multiple G)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simpa using hb)
  have hh := h.shift (by decide) (by decide : 0 < 1) d
  rw [map_mul] at hh
  obtain ⟨e,he⟩ := hh.raise (k:=2) hv (by decide) ((hs.shear 1 d).multiple _)
    (by decide) (by decide) (by decide) (by decide) (by decide) hd
  exact ⟨d,e,he⟩

theorem Region.marked (h : Region P 24) (hs : Source P Q 54 774 (-3))
    (ht : Value P (G*Q) 24 3000 723 v) (hv : v ≠ 0) (hp : Bound (inward 3 2) P (-72))
    (hw : Wide (front P 24 3 2)) :
    ∃ w d e : K, (border (focus2 P)).rootMultiplicity w = 12 ∧
      Bound (inward 3 1) (marks (focus2 P) w d e) (-36) := by
  obtain ⟨w,k,u,hk,_,hm,hu,hu'⟩ := ht.at_child (a:=3) (b:=2) (n:=5000)
    hv (by decide) (by decide) (by decide) hp (by decide) (by decide)
  have hc := h.child_cap (i:=3) (j:=2) (by decide) (by decide) (by decide)
    (by decide) hp hw w hm
  have hs' : Source (center w (focus2 P)) (center w (zoom 3 2 Q)) 36 1548 (-9) :=
    (hs.change (a:=3) (b:=2) (k:=24) (by decide) (by decide) hp).centered w
  rw [map_mul,map_mul] at hu'
  have he := hu'.lower hu hk (hs'.multiple _) (by omega) (by decide)
  norm_num at he
  obtain rfl : k = 12 := by omega
  obtain ⟨d,e,hd⟩ := mark_depth hu' hu hs'
  exact ⟨w,d,e,hm,hd⟩

end J2.ThreeEightyNine.Eights
