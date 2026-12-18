module

public import J2.Orbit363.Weights
public import J2.Opposite.Count

/-! # A silent remainder and one cyclic orbit of equal residues -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (g : Sheet P Q R f J)
include g

theorem simple (hi : i ≤ 18) (z : K) (G : Plane K) : Silent P (G*Q) 2 1 1024 i z := by
  rintro v ⟨U,V,hv,hu,hh⟩
  by_contra he
  have ht := hv.power_weight (by decide) hu (by omega) (hh.trans_ne he)
    ((g.source.multiple G).centered z) (by decide)
  omega

theorem vanish (e : Quint f A z) (hs : Tests P Q b α β)
    (hg : Fit b α β G n h) (hl : n+11 < i) (hi : i ≤ 18) (hh : 4 ∣ (i:ℤ)-2-h)
    (ho : i < 16 ∨ ∀ t, f.rootMultiplicity t ≠ 2) :
    Vanishes (center z P) (center z (G*Q)) 10 1024 i := by
  obtain ⟨S,hS,h₀⟩ := hg.use_test hs hl
  have hq := (hg.grid.mul g.gridQ).character (by decide) (u := 3) (by decide)
    (E := i+31) (by omega)
  have hp := g.gridP.character (by decide) (u := 3) (by decide) (E := 22) (by decide)
  have he : 22+i ≡ i+31+3 [MOD 4] := by rw [Nat.modEq_iff_dvd]; push_cast; omega
  refine Cover.orbit_zero (r := 2) (m := 33) hS g.first g.monic g.degree
    ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [g.fixed]; decide)) (by decide)
    hp hq (by decide) (a := 3) (by decide) he (by decide : 0 < 5) (by omega)
    e.nz (e.order rfl) (fun _ => e.order) ?_ h₀
  intro t ht ht'
  have hw : f.rootMultiplicity t ≤ 2 := by
    by_cases hn : t = 0
    · rw [hn,g.fixed]; decide
    rw [e.orbit.order hn]; exact e.other _ ht'
  by_cases hv : f.rootMultiplicity t = 2
  · have hlt := ho.resolve_right (fun hx => hx _ hv)
    rw [hv]
    intro v hz
    exact weight_early (g.toData.toFace.chart hv (by decide))
      (by decide +kernel) (a := 16) (b := 3) (by decide) rfl (by omega)
      (by decide) hz
  rw [show f.rootMultiplicity t = 1 by omega]
  exact g.simple hi t G

omit [CharZero K] in
theorem value (ht : f.rootMultiplicity t = 2) :
    ∃ w : K, Value (center t P) (center t Q) 4 1024 16 w := by
  have hh : AtIndex P Q (2*33) 1024 16 (entry R 16 65) := ⟨_,_,g.table.forward _,rfl⟩
  obtain ⟨w,_,hw⟩ := hh.root_sum (c := 1) (by rw [map_one,one_mul,g.first])
    one_ne_zero g.monic g.degree (by decide) (by decide) (by decide)
  have hv := hw t ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [ht]; decide))
  rw [ht] at hv
  exact ⟨_,hv⟩

end Sheet

end J2.Orbit363
