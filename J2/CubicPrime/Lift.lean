module

public import J2.CubicPrime.Small
public import J2.Good.IntegralJet
public import J2.Good.Closed
public import J2.GD.Terminal
public import J2.GD.Jet.Amplitude

/-! # Nonvanishing of the two leading amplitudes by specialization -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

universe u

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {f g l H A B : K[X]} {a b c d x J z : K} {p m n w i j k v : ℕ}

theorem lift [Fact (Nat.Prime p)] (t : GD.Terminal 3 4 k 3 p A B f g a J)
    (ht : GD.Agree p (H*f) g) (hi : i < p)
    (hp : p = 3+(v+1)) (hw : max (4*m) (3*n) ≤ p+w)
    (hm : 3*k < 3*(m+1)) (hn : 4*k < 3*(n+1)) (he : n < p)
    (h : ∀ {E : Type u} [Field E] [CharP E p] [IsAlgClosed E] {F G L T : E[X]},
      PrimeCorner.Reduction 4 3 p m n w v F G L → GD.Agree p (T*F) G → T.coeff i ≠ 0) :
    H.coeff i ≠ 0 := by
  obtain ⟨j,hj,heq⟩ := t.bracket
  obtain ⟨O,hp'⟩ := Good.over_prime K (Fact.out : Nat.Prime p)
  let := Good.closed_residue O
  let φ := IsLocalRing.residue O
  obtain ⟨d,F,G,W,_,hF,hG,hs⟩ := PrimeCorner.reduce
    (by decide : 0 < 4) (by decide : 0 < 3) hp hw t.small.base t.large.base
    (by have := t.small.low; omega) (by have := t.large.low; omega) he hj heq φ
  have hf : F.coeff 0 = 1 := by
    apply O.subtype_injective
    rw [← coeff_map,hF,coeff_dilate,t.small.base,pow_zero,mul_one,map_one]
  obtain ⟨U,hU⟩ := quotient_jet hf p G
  have h₂ := hU.map φ
  rw [Polynomial.map_mul] at h₂
  have h₁ := hU.map O.subtype
  rw [Polynomial.map_mul,hF,hG] at h₁
  have hh : GD.Agree p (dilate d H*dilate d f) (dilate d g) := by
    rw [← map_mul]
    exact GD.Agree.of_coeff fun i hi => by rw [coeff_dilate,coeff_dilate,ht.coeff hi]
  have hr := coeff_quotient (by rw [coeff_dilate,t.small.base,pow_zero,mul_one]) h₁ hh hi
  intro hz
  apply h hs h₂
  have hx : U.coeff i = 0 := by
    apply O.subtype_injective
    rw [← coeff_map,hr,coeff_dilate,hz,zero_mul,map_zero]
  rw [coeff_map,hx,map_zero]

def Both (K : Type u) [Field K] (k p : ℕ) : Prop :=
  ∀ {A B f g : K[X]} {a J z : K} {j : ℕ}, GD.Terminal 3 4 k 3 p A B f g a J →
    j = 1 ∨ j = 4 → Residue.Amplitude A (X^j*B) z → z ≠ 0

omit [CharZero K] [IsAlgClosed K] in
theorem both (t : GD.Terminal 3 4 k 3 p A B f g a J)
    (hi : 0 < i) (hp : i < p) (he : 3*k+3*i = j+4*k+1)
    (hn : ∀ H, GD.Agree p (H*f) g → H.coeff i ≠ 0)
    (hv : Residue.Amplitude A (X^j*B) z) : z ≠ 0 := by
  obtain ⟨H,hH⟩ := quotient_jet t.small.base p g
  have hh := hv.compressed t.da
    (natDegree_mul_le.trans (by rw [natDegree_X_pow,t.db]))
    (Nat.mul_pos t.rp t.kp) hi he t.bp (pow_ne_zero _ t.unit)
    t.small.eqn (t.large.shift t.db.le j).eqn (l := H)
    (by rw [mul_comm]; exact hH.symm.lower hp)
  rw [hh]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ t.unit) (pow_ne_zero _ t.unit)) (hn H hH)

theorem both23 : Both K 10 23 := by
  intro A B f g a J z j t hj hv
  refine both (i := 4+j/4) t (by omega) (by omega) (by omega) ?_ hv
  intro H ht
  refine lift (m := 10) (n := 13) (w := 17) (v := 19) t ht (by omega)
    rfl (by decide) (by decide) (by decide) (by decide) ?_
  intro E _ _ _ F G L T h hT
  exact row23 h hT (by omega)

end J2.CubicPrime
