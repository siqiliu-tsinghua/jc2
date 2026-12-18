module

public import J2.SevenGap.First
public import J2.SevenGap.Input
public import J2.Path.SideOrbits
public import J2.Path.SingleOrbit

/-! # Switched moments from a cubic-root crossing -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


def Simple (f : K[X]) := ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7

theorem simple {e g : ℕ} (h : Branch P Q H z g 3 5 e b 3 1 3 2 7)
    (hb : b = 12 ∨ b = 15 ∨ b = 18) (he : e+3 = 3*b) :
    Simple (GD.unitLeading (col H)) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk e b 3 1 3 2 7).corners 3 5).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by
    rcases hb with rfl|rfl|rfl
    · rw [show e = 33 by omega]; decide +kernel
    · rw [show e = 42 by omega]; decide +kernel
    rw [show e = 51 by omega]; decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

def Low (P Q : Plane K) (n d : ℕ) : Prop :=
  ∀ j ≤ d, AtIndex Q (y K^j*P^2) (5*n) 300 4 0

theorem early (h : Face 3 5 3 2 l P Q f J) (hp : Simple f) (hl : 0 < l)
    (hi : i < 4) (hv : AtIndex Q (G*P^2) (5*l) 300 i a) : a = 0 := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  by_contra hn
  obtain ⟨t,k,U,W,hk,_,ht,hu,he,hw⟩ := hr.pole (by omega) (by omega : i < 300) hn
  rw [h.second,order_pow h.monic.ne_zero] at ht
  by_cases hz : f.rootMultiplicity t = 7
  · rw [hz] at ht
    subst k
    have hx := h.chart hz (by decide)
    obtain ⟨A,D,path,_,s⟩ := hx.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
    obtain ⟨rfl,rfl⟩ := path.trivial hx (by decide)
    have hm : Value (center t Q) (center t (G*P^2)) (5*7) 300 i (entry W i (5*7-1)) :=
      ⟨U,W,hu,he,rfl⟩
    have hd : x K^84 ∣ zoom 2 5 (center t (G*P^2)) := by
      have ha : Bound (inward 2 5) (center t P) (-(↑(42:ℕ):ℤ)) := s.first
      rw [map_mul,map_pow,map_mul,map_pow,zoom_eq ha,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have := hm.zoom_min hw hk s.ap s.bp s.second hd (by decide)
    omega
  rw [show f.rootMultiplicity t = 1 by exact le_antisymm ((hp t).resolve_right hz) (by omega)] at ht
  subst k
  have hj : PowerSource (center t Q) (center t (G*P^2)) 15 18 2 := by
    rw [map_mul,map_pow]
    exact ⟨_,9,2,dvd_mul_left _ _,rfl,h.source.swap.centered t⟩
  have := hu.power_weight hk he (by omega) hw hj (by decide)
  omega


end Cubic

end J2.Seven360
