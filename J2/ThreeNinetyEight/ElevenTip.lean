module

public import J2.ThreeNinetyEight.ElevenWeight

/-! # Terminal values of powers of the quartic weight -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363 Cluster

structure Tip (P Q W : Plane K) (Z Y : K[X]) (z a J Λ : K) : Prop
    extends Angle P Q W Z Y z a J Λ where
  early : ∀ ⦃G : Plane K⦄ ⦃i d : ℕ⦄ ⦃v : K⦄, d ≤ 8 → i < 12+d →
    Value (center z P) (center z (G*Q)) 10 1024 i v →
    x K^d ∣ atFive z a W G → v = 0

theorem Input.tip (g : Input P Q H f J M) (hz : f.rootMultiplicity z = 5) (hf : f = (X-C z)^5*A) :
    ∃ W Z Y a, Tip P Q W Z Y z a J (A.eval z) := by
  obtain ⟨U,V,path,h',t⟩ := (g.toFace.chart hz (by decide)).forced
    (by decide +kernel) (a := 2) (b := 1) (by decide) rfl
  obtain ⟨a,W,hc⟩ := path.carry
  have hh := t.endForm h' path g.first g.second (g.toFace.centered z) hf
    (d := 1) rfl (by decide) rfl
  rw [Nat.cast_one,one_mul,div_one] at hh
  refine ⟨W,_,_,a,⟨hh,?_⟩,?_⟩
  case refine_2 =>
    intro G i d v hd hi hv hG
    exact hc.early hv (by decide) t.ap t.bp t.first t.second hG (by omega) (by omega)
  intro G S i v hi hv hG
  obtain ⟨T,ht,he,hd⟩ := hc.leading hv (by decide) t.ap t.bp t.first t.second
    (d := i) hG (by omega) (by omega) hh.da
  exact Amplitude.of_lead hh.da (by decide) ht he hd


theorem Input.early (s : Input P Q B f J M) (e : Quint f A z) (hg : WeightAt G W z a θ)
    (ht : Tip P Q W Z Y z a J Λ) (hk : k ≤ 4)
    (hn : k ≤ 2 ∨ ∀ t, f.rootMultiplicity t ≠ 2) : Early P Q G k := by
  intro j p i v hp hi hm
  by_contra hv
  have hc := s.phase hg.grid (by omega) hm hv
  obtain ⟨u,hu,hv'⟩ := s.sweep e hg.grid (by omega) (hn.imp_left (by omega)) hc hm
  obtain ⟨U,hU,_⟩ := hg.product j p
  exact hv (by rw [hv',ht.early (d := 2*p) (by omega) hi hu ⟨U,hU⟩,mul_zero])

omit [CharZero K] [IsAlgClosed K] in
theorem Tip.leading (ht : Tip P Q W Z Y z a J Λ) (hg : WeightAt G W z a θ) (hp : p ≤ 3)
    (hv : Value (center z P) (center z (y K^j*G^p*Q)) 10 1024 (12+2*p) w) :
    Amplitude Z (C (z^j*(4*z^3)^p)*((X+C θ)^p*Y)) w := by
  obtain ⟨U,hU,hu⟩ := hg.product j p
  have h := ht.read (by omega) hv hU
  rwa [hu,mul_assoc] at h

theorem Input.amplitude (s : Input P Q B f J M) (e : Quint f A z) (hg : WeightAt G W z a θ)
    (ht : Tip P Q W Z Y z a J Λ) (hp : p ≤ 3)
    (ho : p ≤ 1 ∨ ∀ t, f.rootMultiplicity t ≠ 2) (hj : (j+2*p)%4 = 2)
    (hm : Leading P Q G j p 0) : Amplitude Z ((X+C θ)^p*Y) 0 := by
  obtain ⟨v,hv,h⟩ := s.turn e hg.grid hp ho hj hm
  rw [show v = 0 by linear_combination -h/4] at hv
  exact remove_zero (by simp [e.nz]) (ht.leading hg hp hv)

theorem Input.transfer (s : Input P Q B f J M) (e : Quint f A z) (hg : WeightAt G W z a θ)
    (ht : Tip P Q W Z Y z a J Λ) (hp : p ≤ 3)
    (ho : p ≤ 1 ∨ ∀ t, f.rootMultiplicity t ≠ 2)
    (ha : Amplitude Z ((X+C θ)^p*Y) 0) (hm : Leading P Q G j p w) : w = 0 := by
  by_cases hj : (j+2*p)%4 = 2
  · obtain ⟨v,hv,h⟩ := s.turn e hg.grid hp ho hj hm
    rw [h,(ht.leading hg hp hv).unique (ha.scale _),mul_zero,mul_zero]
  exact s.skew hg.grid (by omega) hm hj

end J2.ThreeNinetyEight.ExtraEleven
