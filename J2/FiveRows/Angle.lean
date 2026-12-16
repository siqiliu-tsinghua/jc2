module

public import J2.FiveRows.Place

/-! # Reducing the reversed cubic and both scales at the chosen place -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}

def roots : ℕ → List ℕ
  | 1 => [1,10]
  | 2 => [1,20,105]
  | 3 => [1,30,9,51]
  | 4 => [1,40,13,115,0]
  | 5 => [1,40,13,115]
  | 6 => [1,80,34,76,16,5,91]
  | 7 => [1,120,63,4,161,170,85,172,166,117]
  | 8 => [182,124,24,49,173,123,198,20,185,36,192,36,198,147,42]
  | _ => []

def start (r k : ℕ) := (roots r)[k]?.getD 0

def AtAngle (O : ValuationSubring K) (f : K[X]) : Prop :=
  ∀ k ≤ 3, Red O (f.coeff k) (start 5 k)

theorem seed_adjust (hb : b ≠ 0) (hu : u ≠ 0) (hd : f.natDegree = 3) (hk : k ≤ 3) :
    (adjust b⁻¹ u⁻¹ (seed b f)).coeff k = f.coeff (3-k)*(u⁻¹)^k := by
  rw [adjust,coeff_C_mul,comp_C_mul_X_coeff,seed,coeff_C_mul,coeff_reverse,hd,revAt_le hk]
  field_simp

open FiveSimple in
theorem angle [CharZero K] (hb : b ≠ 0) (hm : f.Monic) (hd : f.natDegree = 3)
    (hs : Shape (f.coeff 2) (f.coeff 1) (f.coeff 0)) :
    ∃ u : K, u ≠ 0 ∧ ∃ O : ValuationSubring K, CharP (ResidueField O) 199 ∧
      AtAngle O (adjust b⁻¹ u⁻¹ (seed b f)) := by
  obtain ⟨u,x,hu,hx,hy,hz,he⟩ := hs
  obtain ⟨O,hO,hr⟩ := place he
  obtain ⟨hs,ht⟩ := coefficients hr
  refine ⟨u,hu,O,hO,fun k hk => ?_⟩
  rw [seed_adjust hb hu hd hk]
  interval_cases k
  · rw [Nat.sub_zero,← hd,coeff_natDegree,hm.leadingCoeff,pow_zero,mul_one]
    simpa [start,roots] using Red.one O
  · rw [show 3-1 = 2 by rfl,hx,pow_one,show u*x*u⁻¹ = x by field_simp]
    simpa [start,roots] using hr
  · rw [show 3-2 = 1 by rfl,hy,show u^2*middle x*(u⁻¹)^2 = middle x by field_simp]
    simpa [start,roots] using hs
  rw [Nat.sub_self,hz,show u^3*last x*(u⁻¹)^3 = last x by field_simp]
  simpa [start,roots] using ht

open Sixteen in
theorem normalized [CharZero K] [IsAlgClosed K] {P Q R H : Plane K} {L : K[X]} {J : K}
    (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40)
    (hs : Opposite.masses L = [1,1,1]) :
    ∃ O : ValuationSubring K, CharP (ResidueField O) 199 ∧
      ∃ T g, Sheet T g 1 ∧ AtAngle O g := by
  obtain ⟨U,V,W,g,_⟩ := raw h hl
  obtain ⟨α,β,J',_,_,s⟩ := h.toColumn.child h.toOnSlope
  obtain ⟨S,hS⟩ := s.clock
  obtain ⟨hm,hd,hc⟩ := FiveSimple.positions hS h.orbits s.monic hs
  obtain ⟨_,_,_,_,ht⟩ := g.simple (seed_simple hm g.bn hs)
  obtain ⟨T,hT⟩ := ht.sheet
  obtain ⟨u,hu,O,hO,he⟩ := angle g.bn hm hd hc
  have hv := hT.stretch (inv_ne_zero g.bn) (inv_ne_zero hu) one_ne_zero
  rw [inv_mul_cancel₀ g.bn] at hv
  exact ⟨O,hO,_,_,hv,he⟩

end J2.FiveRows
