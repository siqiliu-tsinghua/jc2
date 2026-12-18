module

public import J2.Orbit363.Higher
public import J2.Orbit363.Pair

/-! # Terminal residue data common to all four tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

structure Angle (P Q W : Plane K) (Z Y : K[X]) (z a J u : K) : Prop where
  form : EndForm 2 3 5 1 Z Y u J
  read : ∀ ⦃G V : Plane K⦄ ⦃i : ℕ⦄ ⦃v : K⦄, i ≤ 6 →
    Value (center z P) (center z (G*Q)) 10 1024 (12+i) v →
    atFive z a W G = x K^i*V → Amplitude Z (border V*Y) v

structure Polar (Z Y : K[X]) (θ J u : K) : Prop where
  form : EndForm 2 3 5 1 Z Y u J
  nonzero : J ≠ 0
  unit : u ≠ 0
  first : Amplitude Z ((X+C θ)*Y) 0

theorem remove_scale {s : K} (hs : s ≠ 0) (h : Amplitude Z (C s*Y) v) :
    Amplitude Z Y (v/s) := by
  have hh := h.scale s⁻¹
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul,← div_eq_inv_mul] at hh
  exact hh

theorem remove_zero {s : K} (hs : s ≠ 0) (h : Amplitude Z (C s*Y) 0) :
    Amplitude Z Y 0 := by simpa using remove_scale hs h

variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (g : Sheet P Q R f J)
include g

theorem angle (hz : f.rootMultiplicity z = 5) (hf : f = (X-C z)^5*B) :
    ∃ W Z Y a, Angle P Q W Z Y z a J (B.eval z) := by
  obtain ⟨U,V,path,h',t⟩ := (g.toData.toFace.chart hz (by decide)).forced
    (by decide +kernel) (a := 2) (b := 1) (by decide) rfl
  obtain ⟨a,W,hc⟩ := path.carry
  have hh := t.endForm h' path g.first g.second (g.toData.toFace.centered z) hf
    (d := 1) rfl (by decide) rfl
  rw [Nat.cast_one,one_mul,div_one] at hh
  refine ⟨W,_,_,a,hh,?_⟩
  intro G S i v hi hv hG
  obtain ⟨T,ht,he,hd⟩ := hc.leading hv (by decide) t.ap t.bp t.first t.second
    (d := i) hG (by omega) (by omega) hh.da
  exact Amplitude.of_lead hh.da (by decide) ht he hd

theorem read (e : Quint f A z) (hs : Tests P Q b α β) (hf : f = (X-C z)^5*B)
    (hu : B.eval z ≠ 0) :
    ∃ W Z Y U a θ, Polar Z Y θ J (B.eval z) ∧ Angle P Q W Z Y z a J (B.eval z) ∧
      atFive z a W (Orbit363.first b α β (4*z^2*a) z) = x K^2*U ∧
      border U = C (4*z^3)*(X+C θ) := by
  obtain ⟨W,Z,Y,a,ht⟩ := g.angle (e.order rfl) hf
  obtain ⟨θ,U,hU,hb⟩ := first_drop e.nz b α β a W
  have hv := g.vanish e hs (first_fit (z := z) (a := 4*z^2*a)) (i := 14)
    (by decide) (by decide) (by decide) (.inl (by decide))
  have hh := ht.read (i := 2) (by decide) hv hU
  rw [hb,mul_assoc] at hh
  exact ⟨_,_,_,_,_,_,⟨ht.form,g.jn,hu,remove_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ e.nz)) hh⟩,ht,hU,hb⟩

end Sheet

end J2.Orbit363
