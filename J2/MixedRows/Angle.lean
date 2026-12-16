module

public import J2.MixedRows.Place
public import J2.MixedRows.Scale

/-! # The normalized mixed cubic and its simple root -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial IsLocalRing Good Sixteen

variable {K : Type*} [Field K] {a b d : K} {f L : K[X]} {O : ValuationSubring K}
open FiveMixed

def angle (a : K) := (1-C a*X)*(1-X)^2

theorem normal (hb : b ≠ 0) (h : Mother f L a d) :
    adjust b⁻¹ d⁻¹ (FiveRows.seed b L) = angle (a/d) := by
  have hd := h.bn
  rw [adjust,FiveRows.seed,h.factor,sq,reverse_mul_of_domain,reverse_mul_of_domain,
    Mother.linear,Mother.linear]
  simp only [Mother.rev,mul_comp,sub_comp,one_comp,C_comp,X_comp,← mul_assoc]
  rw [← map_mul,← mul_pow,inv_mul_cancel₀ hb,one_pow,map_one,one_mul]
  simp only [← map_mul,mul_inv_cancel₀ hd,map_one,one_mul,angle,div_eq_mul_inv,sq]
  exact mul_assoc ..

theorem root (h : a ≠ 0) : (angle a).eval a⁻¹ = 0 := by
  simp [angle,h]

theorem normalized [CharZero K] [IsAlgClosed K] {P Q R H : Plane K} {J : K}
    (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40)
    (hs : Opposite.masses L = [2,1]) :
    ∃ (O : ValuationSubring K) (T : Board K) (x : K), CharP (ResidueField O) 103 ∧
      Red O x 40 ∧ Sheet T (angle x) 1 := by
  obtain ⟨U,V,W,g,_⟩ := FiveRows.raw h hl
  obtain ⟨α,β,J',_,_,s⟩ := h.toColumn.child h.toOnSlope
  obtain ⟨S,hS⟩ := s.clock
  obtain ⟨u,v,hm⟩ := mother s.monic h.orbits hs
  obtain ⟨O,hO,hx⟩ := place (ratio hm.bn (hm.position hS))
  obtain ⟨T,hT⟩ := sheet g
  have ht := hT.stretch (inv_ne_zero g.bn) (inv_ne_zero hm.bn) one_ne_zero
  rw [normal g.bn hm,inv_mul_cancel₀ g.bn] at ht
  exact ⟨O,_,_,hO,hx,ht⟩

theorem angle_red (h : Red O a 40) : RedPoly O (angle a) (angle 40) := by
  have h1 : RedPoly O 1 1 := by simpa using (Red.one O).const
  exact (h1.sub (h.const.mul (RedPoly.var O))).mul ((h1.sub (RedPoly.var O)).pow 2)

theorem nz [CharP K 103] {n : ℕ} (hn : ¬103 ∣ n) : (n:K) ≠ 0 := by
  rwa [Ne,CharP.cast_eq_zero_iff K 103]

theorem angle_sep [CharP K 103] :
    (40 : K) ≠ 0 ∧ (derivative (angle (40 : K))).eval (40:K)⁻¹ ≠ 0 := by
  have hn : (40 : K) ≠ 0 := by simpa using nz (K := K) (n := 40) (by decide)
  have hh : (1 : K)-(40:K)⁻¹ ≠ 0 := by
    intro he
    have hz : (39 : K) = 0 := by
      have ht := mul_inv_cancel₀ hn
      linear_combination (40:K)*he+ht
    exact nz (K := K) (n := 39) (by decide) (by simpa using hz)
  refine ⟨hn,?_⟩
  simp [angle,derivative_mul,hn,hh]

end J2.MixedRows
