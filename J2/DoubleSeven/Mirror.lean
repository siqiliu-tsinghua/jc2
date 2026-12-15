module

public import J2.DoubleSeven.Symmetry

/-! # The remaining obstruction at the five symmetric ordered pairs -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check.Bezout3

variable {K L : Type*} [CommRing K] [CommRing L]

namespace Frame

variable (p : Frame K)

def extra (A l : K) := p.t A l+(4*p.r-6)*l+16*p.r-8*p.s-8

def mirror := triple p.low p.extra p.skew

theorem mirror_map (φ : K →+* L) : φ p.mirror = (p.map φ).mirror := by
  apply triple_map <;> intro a b <;>
    simp only [low,extra,skew,Frame.map,slopeSkew,t,q₀,q₁,residual,response₁,response₂,
      w₀,w₁,z₀,z₁,x,y,gap,D,delta,gap₂,gap₃,map_mul,map_pow,map_add,map_sub,map_neg,
      map_one,map_ofNat]

theorem extra_deg : Surface p.extra :=
  ((((p.flatT.add (Flat.snd.scale _)).add (Line.const _).flat).sub
    (Line.const _).flat).sub (Line.const _).flat).surface

theorem mirror_zero {A l : K} (h₀ : p.low A l = 0) (h₁ : p.extra A l = 0)
    (h₂ : p.skew A l = 0) : p.mirror = 0 :=
  triple_zero p.low_deg p.extra_deg p.skew_deg h₀ h₁ h₂

end Frame

open Good IsLocalRing TwoTwentyEight

def fixed (i : Fin 5) (K : Type*) [CommRing K] : Frame K :=
  ⟨(seed i).r,(seed i).s,(seed i).r,(seed i).s,-1,-1,-1,(seed i).i,(seed i).i⟩

theorem mirror_ne {F : Type*} [Field F] [CharP F 5189] (i : Fin 5) :
    (system ((seed i).r:F) (seed i).s (seed i).r (seed i).s (-1) (-1)).mirror ≠ 0 := by
  have hn : ∀ j, (fixed j Fp).mirror ≠ 0 := by decide +kernel
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  let φ := ZMod.castHom (dvd_refl 5189) F
  have he : (fixed i Fp).map φ = fixed i F := by simp [fixed,Frame.map]
  have hd := φ.injective.ne (hn i)
  rw [Frame.mirror_map,he,map_zero] at hd
  unfold system
  rw [inv_neg,inv_one,inv_eq_of_mul_eq_one_right (matched (K := F) i).2.2.2.2.2.2.1]
  exact hd

theorem Linked.mirror {F : Type*} [Field F] {B : ValuationSubring F} [CharP (ResidueField B) 5189]
    {i : Fin 5} {p ν r s x y l q t A e n w₀ w₁ : F}
    (d : Linked (-1) r r x y e l t (-1) A n) (w : Coupled (-1) r s r s x y l q t w₀ w₁)
    (g : Chosen B i p ν r s) : t+(4*r-6)*l+16*r-8*s-8 ≠ 0 := by
  have hd := (red_den g.first).ne g.den
  obtain ⟨a,_,b,_,ht⟩ := d.values w (neg_ne_zero.mpr one_ne_zero) hd hd
  intro he
  have hz := Frame.mirror_zero _ a (by rw [Frame.extra,ht]; exact he) b
  have hh := (Red.one B).neg
  obtain ⟨m,h₀,h₁⟩ := system_specializes g.first g.second g.first g.second hh hh
    (neg_ne_zero.mpr one_ne_zero) g.den g.den
  have hv : Red B (system r s r s (-1) (-1)).mirror
      (system ((seed i).r:ResidueField B) (seed i).s (seed i).r (seed i).s (-1) (-1)).mirror := by
    rw [← h₀,← h₁]
    exact ⟨m.mirror,m.mirror_map B.subtype,m.mirror_map (residue B)⟩
  exact hv.ne (mirror_ne i) hz

end Extra

end J2.DoubleSeven
