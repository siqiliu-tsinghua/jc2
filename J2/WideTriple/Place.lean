module

public import J2.WideTriple.Head
public import J2.Check.Monic

/-! # A prescribed residue for either leading root -/

@[expose] public section
noncomputable section
namespace J2.WideTriple
open Check Good IsLocalRing Direct Polynomial

variable {K : Type*} [Field K] {σ : ℕ → K} {O : ValuationSubring K}
    {k p m : ℕ} {g c d e : K} {u : ResidueField O}

open Check.Packed

def quadratic (d : ℕ) : List ℤ := [-(d:ℤ),0]

theorem irreducible {d q : ℕ} (hp : Nat.Prime q) (ho : q = 2*m+1)
    (hd : ¬ q ∣ d) (ht : (d : ZMod q)^m ≠ 1) :
    Irreducible (monicVal (X : ℤ[X]) (quadratic d)) := by
  obtain ⟨hm,hdeg⟩ := monic_degree (quadratic d)
  apply irreducible_of_no_fixed hp hm (by rw [hdeg]; exact Nat.zero_lt_succ _)
  intro F _ _ z hz n hn hl
  rw [hdeg] at hl
  norm_num [quadratic] at hl
  rw [show n = 1 by omega,pow_one]
  rw [monic_eval] at hz
  have he : z^2 = (d : F) := by
    simp only [quadratic,monicVal,Int.cast_neg,Int.cast_natCast,Int.cast_zero,mul_one,
      zero_add] at hz
    linear_combination hz
  have hne : z ≠ 0 := by
    intro h
    apply hd
    apply (CharP.cast_eq_zero_iff F q d).mp
    rw [← he,h,zero_pow (by decide : 2 ≠ 0)]
  intro hh
  have hu : (d:F)^m = 1 := by
    apply mul_right_cancel₀ hne
    rw [← he,← pow_mul,← pow_succ,← ho,hh,one_mul]
  apply ht
  let _ : Fact q.Prime := ⟨hp⟩
  let φ := ZMod.castHom (dvd_refl q) F
  apply (RingHom.injective φ)
  rwa [map_pow,map_natCast,map_one]

theorem Head.place [CharZero K] {r a : ℕ} (h : Head k g c d e)
    (hp : Nat.Prime p) (hn : ¬ p ∣ 6*(2*k+1))
    (hi : Irreducible (monicVal (X : ℤ[X]) (quadratic (3*(k+1)))))
    (hz : (a : ZMod p)^2 = (3*(k+1) : ZMod p))
    (hr : (6*(2*(k:ZMod p)+1))*r = (a:ZMod p) + 3*(k+1)) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) p ∧ Red A g r := by
  let z : K := 6*(2*(k:K)+1)*g-3*(k+1)
  let f := monicVal (X : ℤ[X]) (quadratic (3*(k+1)))
  have hv : aeval z f = 0 := by
    unfold f
    rw [monic_eval]
    norm_num [quadratic,monicVal,z]
    linear_combination 3*h.angle
  have hv' : aeval (a:ZMod p) f = 0 := by
    unfold f
    rw [monic_eval]
    norm_num [quadratic,monicVal]
    linear_combination hz
  obtain ⟨A,hA,ha⟩ := over_root hp (monic_degree _).1 hi hv hv'
  have hn' : (↑(6*(2*k+1)) : ResidueField A) ≠ 0 := by
    rwa [Ne,CharP.cast_eq_zero_iff _ p]
  refine ⟨A,hA,(ha.add (Red.nat A (3*(k+1)))).solve (Red.nat A (6*(2*k+1))) hn' ?_ ?_⟩
  · push_cast
    simp [z]
  have ht := congrArg (ZMod.castHom (dvd_refl p) (ResidueField A)) hr
  push_cast
  simpa only [map_mul,map_add,map_one,map_ofNat,map_natCast] using ht

end J2.WideTriple
