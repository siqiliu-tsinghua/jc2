module

public import J2.FourteenC.Origin

/-! # Excluding the separated mark of the third family -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem separated (r : Gauge O 420) (s : Setup O) (h : Fixed 3 4 (5*s.u) P)
    (hQ : Moving 3 10 (5*s.u) Q) (hV : Pure 3 (5*s.u) V) (he : s.F = P*(Q*V)) :
    False := by
  obtain ⟨a,u,c,ht⟩ := triple r s hQ
  obtain ⟨hp,hp',hp₀,hd⟩ := origin r s h
  obtain ⟨_,hv,hv',_⟩ := hV.factor
  let ψ := proj r.π 121
  have hf : s.f = reflect 3 Q*reflect 3 P*reflect 5 V := by
    rw [← reflect_reflect (N:=11) (p:=s.f),← Setup.F,he,show 11 = 3+(3+5) by decide,
      reflect_mul _ _ h.size.le (natDegree_mul_le.trans (Nat.add_le_add hQ.size.le hv.le)),
      reflect_mul _ _ hQ.size.le hv.le]
    ring
  have ha : Approx s r 121 a (V.coeff 0) (P.coeff 2) (P.coeff 1) u c := by
    refine ⟨by decide,by decide,ht.center,(pow_dvd_pow _ (by decide : 35 ≤ 60)).trans hp,
      (pow_dvd_pow _ (by decide : 70 ≤ 120)).trans hp',ht.middle,ht.bottom,?_⟩
    have hz : ψ (P.coeff 0) = 0 :=
      vanish.mpr ((pow_dvd_pow _ (by decide : 121 ≤ 180)).trans hp₀)
    rw [hf,ht.form,reflect_cubic h.monic h.size,Polynomial.map_mul,
      hV.forward ψ (by rw [map_mul,r.vanish_five (by decide),zero_mul])]
    unfold ψ at hz ⊢
    simp only [model,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,
      map_X,map_C,hz,map_zero,zero_mul,add_zero]
  exact ht.visible (ha.three hv' (hd ha.high.1))

theorem three (s : Setup O) (hf : s.f.map red = (1+X)^3*bar 3) : False := by
  obtain ⟨r⟩ := gauge (O:=O) (by decide : 0 < 420)
  have hs := s.stem.map red
  rw [hf] at hs
  have hn : (3:E) ≠ 0 := by
    simpa using (show ((3:ℕ):E) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff E 5];decide)
  have hu : (3:E) ≠ 1 := by
    intro he
    apply one_ne_zero (α:=E)
    linear_combination -2*he+five E
  obtain ⟨P,Q,V,he,h,hQ,hV⟩ := s.separate hf hn hu hs.third.1
    (by decide : 3+3 = 6) (by decide : 4+5*2 = 14)
  exact separated r s h hQ hV he

end J2.FourteenC
