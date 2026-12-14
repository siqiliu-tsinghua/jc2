module

public import J2.Seventeen.Integral
public import J2.Seventeen.Ninth
public import J2.Seventeen.Seventh

/-! # Characteristic-zero moment tests, including a correction divisible by seven -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K E : Type*} [Field K] [Field E] {P Q f g s : K[X]} {u L : K}

def Test (f s : K[X]) : Prop :=
  ∀ i j k : ℤ, ¬ (7:ℤ) ∣ i → ¬ (7:ℤ) ∣ j → (7:ℤ) ∣ k →
    i*s.coeff 6*s.coeff 8+j*(s.coeff 7)^2+k*f.coeff 1*s.coeff 6*s.coeff 7 ≠ 0

theorem NoMixedZero.test [CharP K 7] (h : NoMixedZero s) (f : K[X]) : Test f s := by
  intro i j k hi hj hk he
  have hz (z : ℤ) : (z:K) = 0 ↔ (7:ℤ) ∣ z := CharP.intCast_eq_zero_iff K 7 z
  rw [(hz k).mpr hk,zero_mul,zero_mul,zero_mul,add_zero] at he
  exact h i j (mt (hz i).mp hi) (mt (hz j).mp hj) he

theorem lift_test {R : ValuationSubring K} (φ : R →+* E) {F S : Polynomial R}
    {a : K} (hf : F.map R.subtype = Good.dilate a f)
    (hs : S.map R.subtype = Good.dilate a s) (ht : Test (F.map φ) (S.map φ)) :
    Test f s := by
  intro i j k hi hj hk he
  have hw : (i:R)*S.coeff 6*S.coeff 8+j*(S.coeff 7)^2+
      k*F.coeff 1*S.coeff 6*S.coeff 7 = 0 := by
    apply R.subtype_injective
    simp only [map_add,map_mul,map_pow,map_intCast,map_zero,← coeff_map,hf,hs,coeff_dilate]
    linear_combination a^14*he
  apply ht i j k hi hj hk
  simpa only [map_add,map_mul,map_pow,map_intCast,map_zero,coeff_map] using congrArg φ hw

structure Angle (f s : K[X]) : Prop extends Units s where
  jet : Jet 1 2 10 f s
  next_hankel : NextHankel s
  seventh : s.coeff 7 ≠ 0
  paired : 5*s.coeff 6*s.coeff 8 ≠ 6*(s.coeff 7)^2
  test : Test f s

theorem angle [CharZero K] [IsAlgClosed K] (t : Terminal 2 3 17 3 28 P Q f g u L) :
    ∃ s, Angle f s := by
  obtain ⟨s,hs,hd⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 10) t.jet.base
  obtain ⟨R,hR⟩ := over_prime K (by decide : Nat.Prime 7)
  let E := AlgebraicClosure (IsLocalRing.ResidueField R)
  let φ := (algebraMap (IsLocalRing.ResidueField R) E).comp (IsLocalRing.residue R)
  obtain ⟨a,F,S,G,H,A,B,_,hf,hu,q,h₀,hh⟩ := reduce (n := 9) φ t hs (by omega) (by decide)
  have hv := lift_test φ hf hu ((q.noMixedZero h₀ (hh.lower (by decide))).test _)
  have p := pair t
  refine ⟨s,⟨p.sixth (hs.lower (by decide)),?_,?_⟩,hs,lift_hankel φ hu (q.next_hankel h₀ hh),
    p.seventh (hs.lower (by decide)),?_,hv⟩
  · intro he
    apply hv 1 (-1) 0 (by decide) (by decide) (by decide)
    push_cast
    linear_combination he
  · intro he
    apply hv 2 (-5) 0 (by decide) (by decide) (by decide)
    push_cast
    linear_combination he
  intro he
  apply hv 5 (-6) 0 (by decide) (by decide) (by decide)
  push_cast
  linear_combination he

end J2.Seventeen
