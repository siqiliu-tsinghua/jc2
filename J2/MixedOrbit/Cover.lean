module

public import J2.MixedOrbit.Projection
public import J2.Dense.Horner

/-! # Coverage of the whole product of the position and the two shape equations -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

open J2.Dense
namespace Data

variable {K : Type*} [Field K] {x y z a b w : K} {E : Term.Env K}

variable [CharP K 61]

theorem ninth_full (K : Type*) [Field K] [CharP K 61] :
    Check.Horner.val (X:K[X]) ninth ≠ 0 ∧
    (Check.Horner.val (X:K[X]) ninth).natDegree = 9 := by
  apply horner_degree K [-1048576,6488064,-18743296,32800768,-38019072,30098432,
    -16206848,5705472,-1188640] 111435
  intro h
  exact (by decide : ¬61 ∣ 111435) ((CharP.cast_eq_zero_iff K 61 _).mp (by simpa using h))

theorem shape_full (K : Type*) [Field K] [CharP K 61] :
    Check.Horner.val (X:K[X]) shape ≠ 0 ∧
    (Check.Horner.val (X:K[X]) shape).natDegree = 4 := by
  apply horner_degree K [48,-120,435,-440] 750
  intro h
  exact (by decide : ¬61 ∣ 750) ((CharP.cast_eq_zero_iff K 61 _).mp (by simpa using h))

def parameter (a b c : K) := a+b+2*c

theorem cover_closed [IsAlgClosed K] (ha : Check.Horner.val a ninth = 0)
    (hb : Check.Horner.val b shape = 0) (hw : Check.Horner.val w shape = 0) :
    val (parameter a b w) modulus = 0 ∧
    val (parameter a b w) mu = a ∧ val (parameter a b w) outerRatio = b ∧
    val (parameter a b w) innerRatio = w := by
  obtain ⟨hn,hd⟩ := degree_poly K (m := 255) (d := 144) (w := modulus) (by decide) (by decide)
  have H := ninth_full K
  have G := shape_full K
  have ht := triples (fun x => val x mu) (fun x => val x outerRatio)
    (fun x => val x innerRatio) parameter hn H.1 G.1 G.1
    (by rw [hd,H.2,G.2]) (fun t h => ?_)
    ((horner_eval a ninth).trans ha) ((horner_eval b shape).trans hb) ((horner_eval w shape).trans hw)
  · rw [eval_poly] at ht
    exact ht
  rw [eval_poly] at h
  rw [horner_eval,horner_eval,horner_eval]
  exact simple h

theorem cover (ha : Check.Horner.val a ninth = 0) (hb : quartic b = 0) (hw : quartic w = 0) :
    ∃ x, val x modulus = 0 ∧ val x mu = a ∧ val x outerRatio = b ∧ val x innerRatio = w := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  have h (z : K) (l : List ℤ) (hz : Check.Horner.val z l = 0) :
      Check.Horner.val (φ z) l = 0 := by
    rw [← Check.Horner.map_val,hz,map_zero]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cover_closed (h a _ ha) (h b shape ((shape_eq b).trans hb))
    (h w shape ((shape_eq w).trans hw))
  refine ⟨parameter a b w,?_,?_,?_,?_⟩
  all_goals
    apply φ.injective
    simp only [val,map_value,parameter,map_add,map_mul,map_ofNat,map_zero]
  · exact h₀
  · exact h₁
  · exact h₂
  exact h₃

end Data

end J2.MixedOrbit
