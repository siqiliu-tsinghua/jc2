module

public import J2.OneSixtyFive.Realization
public import J2.OneSixtyFive.Corner.Residue
public import J2.Poles.ResidueCap

/-! # Two nonzero residues for an isolated sevenfold root in ratio three to five -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

open OneSixtyFive.Seven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R A B : Plane K}
    {f W : Polynomial K} {J : K} {m n γ : ℕ}

theorem Principal.seven_moments (h : Principal 3 5 3 2 m 7 n P Q f W J)
    (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    W.coeff 6 ≠ 0 ∧ ∃ A B : Plane K, QuotientPair P Q A B (m+6) (2*m+6) ∧
      entry A 4 3 ≠ 0 := by
  have hh := h.chart (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨P',Q',path,_,t⟩ := hh.forced (by decide +kernel) (by decide : Nat.Coprime 2 5) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hh (by decide)
  obtain ⟨A,B,hw,he⟩ := quotients_of h hs t
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have hp : entry P' 0 21 = g.eval 0^3 := by
    rw [entry,← border_coeff,h.first,hg,mul_pow,← pow_mul,coeff_X_pow_mul _ (7*3) 0,
      coeff_zero_eq_eval_zero,eval_pow]
  have hq : entry Q' 0 35 = g.eval 0^5 := by
    rw [entry,← border_coeff,h.second,hg,mul_pow,← pow_mul,coeff_X_pow_mul _ (7*5) 0,
      coeff_zero_eq_eval_zero,eval_pow]
  obtain ⟨u,v,σ,_,_,a,r⟩ := leading_frame hn hp hq t h.equation h.jn hw
  exact ⟨fun hz => r.sixth (by rw [a.b.read 6 5 (by decide) (by decide),he,hz,mul_zero]),
    A,B,hw,fun hz => r.firstMoment (by rw [a.a.read 4 3 (by decide) (by decide),hz,mul_zero])⟩

theorem Data.seven_moments (h : Data 3 5 3 2 m γ P Q R f J) (hγ : 0 < γ)
    (hm : 7 < m) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1) :
    OuterWitness P (3*m) 9 γ ∧ ∃ A B : Plane K, QuotientPair P Q A B (m+6) (2*m+6) ∧
      entry A 4 3 ≠ 0 := by
  have hp : Principal 3 5 3 2 m 7 0 P Q f (slice R (3*m-1)) J :=
    ⟨h.monic,h.degree,hz,h.clock,h.first,h.second,h.jn,h.equation,by decide,
      by omega,h.table.poly,by rw [h.table.monic.top]; simp,
      h.table.second.axis_of_level (by exact_mod_cast hγ)⟩
  obtain ⟨hn,hr⟩ := hp.seven_moments hs
  rw [slice_coeff] at hn
  exact ⟨h.witness hγ (by decide) (by decide) (by omega) (z := 0)
    (by omega) (by omega) hn,hr⟩

end J2.Poles
