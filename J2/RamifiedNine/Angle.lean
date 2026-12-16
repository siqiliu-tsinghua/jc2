module

public import J2.Path.Covered
public import J2.Poles.GroupMoments
public import J2.Poles.Five
public import J2.TwoTen.Nine.Expansion
public import J2.Residue.UnitLeading
public import J2.Residue.LinearWeight

/-! # The conjugate ninefold orbit for a nonmonic column -/

@[expose] public section
noncomputable section
namespace J2.RamifiedNine
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V T W G : Plane K} {f : K[X]} {a J z v : K} {i : ℕ}

open scoped Classical

structure Pair (U V : Plane K) (f : K[X]) (a J : K) : Prop extends Face 2 3 5 3 25 U V f J where
  nz : a ≠ 0
  orbit : ∀ x : K, x^2 = a^2 → f.rootMultiplicity x = 9
  light : ∀ x : K, x^2 ≠ a^2 → f.rootMultiplicity x ≤ 1
  origin : f.IsRoot 0
  firstChar : Cover.Character 5 2 10 U
  nextChar : Cover.Character 5 2 20 (y K^1*V)

theorem Pair.small (h : Pair U V f a J) (hi : i ≤ 5) (hp : 0 < f.rootMultiplicity z)
    (hl : z^2 ≠ a^2)
    (hv : Value (center z U) (center z (G*V)) (2*f.rootMultiplicity z) 256 i v) : v = 0 := by
  rw [show f.rootMultiplicity z = 1 by have := h.light z hl; omega] at hv
  obtain ⟨_,_,hr,hb,he⟩ := hv
  by_contra hn
  have := hr.power_weight (by omega) hb (by omega : i+2*10 < 256)
    (he.trans_ne hn) ((h.source.multiple G).centered z) (by omega)
  omega

theorem Pair.delay (h : Pair U V f a J) (hw : Piece U (G*V) T W 50 256) :
    X^5 ∣ slice W 49 := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hv : AtIndex U (G*V) (2*25) 256 j ((slice W 49).coeff j) :=
    ⟨_,_,hw,(slice_coeff W j 49).symm⟩
  obtain ⟨w,he,hw⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have hv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases e : t^2 = a^2
  · have ho := h.orbit t e
    rw [ho] at hv
    exact weight_early (h.chart ho (by decide)) (a := 1) (b := 2)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hv
  exact h.small hj.le hp e hv

theorem Pair.signal_weight (h : Pair U V f a J) (hg : (border G).eval a ≠ 0)
    (hc : Cover.Character 5 2 20 (G*V))
    (hv : AtIndex U (G*V) 50 256 5 0) : False := by
  obtain ⟨T,W,hw,hz⟩ := hv
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hp := h.orbit a rfl
  have hx : Vanishes (center a U) (center a (G*V)) 18 256 5 := by
    refine Cover.orbit_zero hw hb h.monic h.degree h.origin (by decide) h.firstChar
      hc (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide)
      h.nz hp h.orbit ?_ hz
    exact fun _ ht hn _ hh => h.small le_rfl ht hn hh
  have g := h.chart hp (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero a
  rw [hp] at hF
  have form := t.endForm g Shifts.refl h.first h.second
    (h.centered a) hF (d := 1) rfl (by decide) rfl
  rw [← pow_one V] at hx
  obtain ⟨R,hd,hr,hdiv⟩ := hx.unit_leading hg (by decide)
    t.ap t.bp t.first t.second rfl (by decide) form.da
  rw [pow_one] at hdiv
  exact TwoTen.Nine.fifth form (by norm_num [h.jn]) hd hdiv hr

theorem Pair.signal (h : Pair U V f a J)
    (hv : AtIndex U (y K^1*V) 50 256 5 0) : False :=
  h.signal_weight (by simp [h.nz]) h.nextChar hv

end J2.RamifiedNine
