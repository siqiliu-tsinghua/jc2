module

public import J2.Poles.Return
public import J2.Eleven375.Tests
public import J2.Residue.RationalSharp
public import J2.Residue.WeightedKill
public import J2.Residue.ReadZoom
public import J2.Path.Apply

/-! # Separating the elevenfold contribution from the axis and the simple root -/

@[expose] public section
noncomputable section
namespace J2.Eleven375
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H T R S : Plane K} {z J a b u v : K} {f g l A B W : K[X]} {i j d w : ℕ}
variable {p : K[X]} {G : Plane K}

structure Panel (U V R : Plane K) (f p : K[X]) (J z : K) : Prop extends
    Data 3 5 15 4 15 1 U V R f J where
  root : f.rootMultiplicity z = 11
  nz : z ≠ 0
  zero : f.rootMultiplicity 0 = 3
  light : ∀ t, t ≠ 0 → t ≠ z → f.rootMultiplicity t ≤ 1
  base : p.eval 0 = 0
  original : ∃ P Q : Plane K, Bound (inward 5 1) P (-45) ∧ Bound (inward 5 1) Q (-75) ∧
    ∀ {i : ℕ} {v : K} {G : Plane K}, Value (U^3) (G*V^2) 27 600 i v →
      Value (P^3) (subst (x K) (y K+along p) G*Q^2) 27 600 i v

theorem input (g : Branch P Q H z 75 3 5 60 15 5 1 15 4 11) :
    ∃ U V R f p J, Panel U V R f p J (z^5) := by
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hm := g.corners ho hz
  rw [show (Sieve.Edge.mk 60 15 5 1 15 4 11).corners 3 5 = [(0,[11,1])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 12 := by rw [← Opposite.masses_total,hm.2]; rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    rw [GD.unit_order g.col_ne,g.column_mass ho,hd]
  have hh := g.column_positions ho
  obtain ⟨a,b,R,J,h⟩ := Cover.full_coordinates g (γ := 6) rfl rfl
  obtain ⟨U,V,S,h',p,hp,t⟩ := unit_preserving h (by decide) (by decide)
    (by omega) (by omega) (by decide)
  refine ⟨U,V,S,_,p,J,h',?_,pow_ne_zero 5 g.root_ne,h₀,?_,hp,_,_,
    Cover.original_bound g.leading_left.bound a,Cover.original_bound g.leading_right.bound b,
    fun hv => t (by decide) hv⟩
  · rw [hh.order (pow_ne_zero 5 g.root_ne),pow_one,hz]
  intro x hx he
  rw [hh.order hx,pow_one]
  have := Cover.two_orders hh.ne he
  omega

namespace Panel

variable (h : Panel U V R f p J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem axis (hi : i < 20+w) (hw : w ≤ 10)
    (hg : x K^w ∣ zoom 5 1 (subst (x K) (y K+along p) G))
    (hv : Value (U^3) (G*V^2) 27 600 i v) : v = 0 := by
  obtain ⟨P,Q,hp,hq,t⟩ := h.original
  have hd : x K^(w+150) ∣ zoom 5 1 (subst (x K) (y K+along p) G*Q^2) := by
    rw [map_mul,map_pow,zoom_eq (m := 75) hq,pow_add,mul_pow,← pow_mul]
    exact mul_dvd_mul hg (dvd_mul_right _ _)
  by_contra hn
  have := (t hv).zoom_min hn (by decide) (by decide : 0 < 5) (by decide : 0 < 1)
    (by simpa using hp.inward_power (m := 9) 3) hd (by omega)
  omega

theorem select (hg : Bound (dir 1 1) G (d:ℤ)) (hi : 150+d < i+134)
    (hl : i < 20+w) (hw : w ≤ 10)
    (ha : x K^w ∣ zoom 5 1 (subst (x K) (y K+along p) G)) :
    Value (center z (U^3)) (center z (G*V^2)) 99 600 i 0 := by
  have hp := level_pow h.table.first 3
  have hq := level_pow h.table.second 2
  obtain ⟨W,hw',he⟩ := Data.diagonal_test (h.table.monic.pow 3) (by decide) hp hq
    hg (N := 600) (i := i) (by omega)
  have hb : border (U^3) = f^9 := by rw [map_pow,h.first,← pow_mul]
  have ht : f.IsRoot 0 := (rootMultiplicity_pos h.monic.ne_zero).mp (by rw [h.zero]; decide)
  obtain ⟨b,he',ht'⟩ := hw'.gather (r := 9) (m := 15) hb h.monic h.degree ht (by decide) (i := i) (by omega)
    (xs := [z]) (by simp [h.nz.symm]) (by intro t ht; rw [List.mem_singleton.mp ht,h.root]; decide)
    (by
      intro t hm hn v hv
      by_cases h₀ : t = 0
      · subst t
        rw [h.zero] at hv
        exact h.axis hl hw ha (by simpa [center] using hv)
      have hx := h.light t h₀ (by simpa using hn)
      obtain ⟨_,_,hr,he,rfl⟩ := hv
      by_contra hy
      have hj := (((h.source.power 2).denominator (by decide : 0 < 3)).multiply G).centered t
      have := hr.rational_weight (Nat.mul_pos (by decide) hm) he (by omega) hy hj (by omega)
      rw [show f.rootMultiplicity t = 1 by omega] at this
      omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he] at he'
  simpa only [h.root,he'] using ht' z (by simp)

end Panel

end J2.Eleven375
