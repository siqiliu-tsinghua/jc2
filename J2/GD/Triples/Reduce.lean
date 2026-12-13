module

public import J2.GD.Triples.Criterion
public import J2.Good.Plane

/-! # Integrality and reduction of the normalized cancellation equations -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open IsLocalRing Good

variable {K : Type*} [Field K] {R : ValuationSubring K} {a b c d x y z m : K}

theorem unscale {n : ℕ} (hn : (n : ResidueField R) ≠ 0) (h : (n:K)*x ∈ R) : x ∈ R := by
  obtain ⟨u,hu⟩ := Red.exists_of_mem h
  exact (hu.solve (Red.nat R n) hn (r := u/(n : ResidueField R)) rfl (mul_div_cancel₀ _ hn)).mem

theorem integral_root (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (h : x^3+a*x^2+b*x+c = 0) : x ∈ R := by
  by_cases hn : x = 0
  · rw [hn]; exact R.zero_mem
  rcases R.mem_or_inv_mem x with he|he
  · exact he
  have hx : x = -a-b*x⁻¹-c*(x⁻¹)^2 := by
    field_simp
    linear_combination h
  rw [hx]
  exact sub_mem (sub_mem (neg_mem ha) (mul_mem hb he)) (mul_mem hc (pow_mem he 2))

theorem integral_ratio (R : ValuationSubring K) (h : ratio m = 0) : m ∈ R := by
  apply integral_root (neg_mem (ofNat_mem R 11)) (ofNat_mem R 11) (neg_mem R.one_mem)
  unfold ratio at h
  linear_combination h

theorem integral_parameter (h : Shape a b c d) (hn : (320 : ResidueField R) ≠ 0) :
    a ∈ R := by
  by_cases hz : a = 0
  · rw [hz]; exact R.zero_mem
  rcases R.mem_or_inv_mem a with he|he
  · exact he
  apply unscale (n := 320) (by simpa)
  have heq : 320*a = -320-160*a⁻¹-64*(a⁻¹)^2-11*(a⁻¹)^3 := by
    field_simp
    linear_combination h.quartic
  rw [Nat.cast_ofNat,heq]
  exact sub_mem (sub_mem (sub_mem (neg_mem (ofNat_mem R 320))
    (mul_mem (ofNat_mem R 160) he)) (mul_mem (ofNat_mem R 64) (pow_mem he 2)))
    (mul_mem (ofNat_mem R 11) (pow_mem he 3))

theorem integral_coeffs (h : Shape a b c d) (hn : (320 : ResidueField R) ≠ 0) :
    a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R := by
  have h₂ : (2 : ResidueField R) ≠ 0 := fun e => hn (by linear_combination 160*e)
  have h₁ : (10 : ResidueField R) ≠ 0 := fun e => hn (by linear_combination 32*e)
  have ha := integral_parameter h hn
  refine ⟨ha,unscale (n := 2) (by simpa) ?_,unscale (n := 10) (by simpa) ?_,
    unscale (n := 2) (by simpa) ?_⟩
  · rw [Nat.cast_ofNat,h.second]
    exact sub_mem (add_mem (mul_mem (ofNat_mem R 14) (pow_mem ha 2))
      (mul_mem (ofNat_mem R 4) ha)) R.one_mem
  · rw [Nat.cast_ofNat,h.third]
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem R 70) (pow_mem ha 3))
      (mul_mem (ofNat_mem R 60) (pow_mem ha 2))) (mul_mem (ofNat_mem R 25) ha))
      (ofNat_mem R 4)
  · rw [Nat.cast_ofNat,h.offset]
    exact sub_mem (mul_mem (ofNat_mem R 6) (pow_mem ha 2)) R.one_mem

/-- Transfer polynomial equations to any field via an integral model. -/
theorem Witness.transport {F B : Type*} [Field F] [CommRing B]
    (φ : B →+* K) (ψ : B →+* F) (hi : Function.Injective φ)
    (a b c d x y z m : B)
    (h : Witness (φ a) (φ b) (φ c) (φ d) (φ x) (φ y) (φ z) (φ m)) :
    Witness (ψ a) (ψ b) (ψ c) (ψ d) (ψ x) (ψ y) (ψ z) (ψ m) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈,h₉,h₀⟩ := h
  simp only [zeroAt,ratio,obstruction,test,weight,← map_one φ,← map_zero φ,← map_ofNat φ,
    ← map_pow φ,← map_mul φ,← map_add φ,← map_sub φ,hi.eq_iff]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [zeroAt,ratio,obstruction,test,weight,← map_one ψ,← map_zero ψ,← map_ofNat ψ,
      ← map_pow ψ,← map_mul ψ,← map_add ψ,← map_sub ψ]
    apply congrArg ψ
    assumption

theorem special (h : Cancel K) (R : ValuationSubring K)
    (hn : (320 : ResidueField R) ≠ 0) : Cancel (ResidueField R) := by
  obtain ⟨a,b,c,d,x,y,z,m,hw⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := integral_coeffs hw.toShape hn
  have hr {v : K} (he : zeroAt a b c d v = 0) : v ∈ R :=
    integral_root (sub_mem ha R.one_mem) hb (sub_mem hc hd) he
  exact ⟨_,_,_,_,_,_,_,_,Witness.transport (algebraMap R K) (residue R)
    (fun _ _ h => Subtype.ext h) ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    ⟨x,hr hw.first⟩ ⟨y,hr hw.secondRoot⟩ ⟨z,hr hw.last⟩ ⟨m,integral_ratio R hw.branch⟩ hw⟩

end J2.GD.Triples
