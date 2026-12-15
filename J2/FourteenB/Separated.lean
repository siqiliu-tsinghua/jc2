module

public import J2.FourteenB.Origin

/-! # The isolated mark three forces an impossible quartic remainder -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem separated (r : Gauge O 2200) (s : Setup O) (h : Fixed 2 9 (5*s.u) P)
    (hQ : Moving 4 5 (5*s.u) Q) (hV : Pure 3 (5*s.u) V) (he : s.F = P*(Q*V)) :
    False := by
  obtain ⟨hb,hk⟩ := origin r s h
  obtain ⟨_,hv,hv',_⟩ := hV.factor
  have h₄ : ((4:ℕ):E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide
  obtain ⟨a,F,G,H,ha,hF,hf,hg,hc,⟨w⟩⟩ := hQ.center h₄ s.low s.ne (by decide)
  have hm : F.Monic := by
    have hp := hQ.monic
    rwa [hF,Monic,leadingCoeff_taylor] at hp
  have hd := w.rigid hc (moving_rigid (.inl ⟨hf,hg⟩))
  have hl := w.level s.unit hd
  rw [hf,hg] at hl
  have hw := r.order hl (by decide) (by decide : 275*height 0 4 5 = 2200)
  have h₃ := (hc rfl).2
  rw [hf] at h₃
  have hs : s.f = reflect 4 Q*reflect 2 P*reflect 5 V := by
    rw [← reflect_reflect (N:=11) (p:=s.f),← Setup.F,he,show 11 = 2+(4+5) by decide,
      reflect_mul _ _ h.size.le (natDegree_mul_le.trans (Nat.add_le_add hQ.size.le hv.le)),
      reflect_mul _ _ hQ.size.le hv.le]
    ring
  let ψ := proj r.π 1001
  have hh : Pattern s r 1001 a (V.coeff 0) (P.coeff 1) (P.coeff 0)
      (F.coeff 2) (F.coeff 1) (F.coeff 0) := by
    refine ⟨by decide,by decide,ha,.inr hv',hb,hk,
      w.first.divides w.nz hw.dvd (by rw [hf];decide),
      w.first.divides w.nz hw.dvd (by rw [hf];decide),
      w.first.divides w.nz hw.dvd (by rw [hf];decide),?_⟩
    rw [hs,hF,reflect_four hm hf h₃,reflect_two h.monic h.size,
      Polynomial.map_mul,hV.forward ψ (by rw [map_mul,r.vanish_five (by decide),zero_mul])]
    simp only [form,bent,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_one,
      map_C,map_X,ψ]
  obtain ⟨hu,hv⟩ := hh.three hv' (w.first.divides w.nz hw.dvd (by rw [hf]))
    (w.first.divides w.nz hw.dvd (by rw [hf])) (w.first.divides w.nz hw.dvd (by rw [hf]))
  apply two_scales w hf hg h₃ hd (by decide : 0 < 50) (by decide)
    (ρ:=1) (r:=r) (k:=275) (by rw [one_mul];exact hw)
    ((pow_dvd_pow _ (by decide : 51 ≤ 275)).trans hw.dvd)
  · rw [one_pow,one_mul];exact hu
  rw [one_pow,one_mul]
  exact (pow_dvd_pow _ (by decide : 275*3+(50+1) ≤ 1001)).trans hv

theorem three (s : Setup O) (hf : s.f.map red = (1+X)^4*bar 3) : False := by
  obtain ⟨r⟩ := gauge (O:=O) (by decide : 0 < 2200)
  have hs := s.stem.map red
  rw [hf] at hs
  have hn : (3:E) ≠ 0 := by
    simpa using (show ((3:ℕ):E) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff E 5];decide)
  have hu : (3:E) ≠ 1 := by
    intro he
    apply one_ne_zero (α:=E)
    linear_combination -2*he+five E
  obtain ⟨P,Q,V,he,h,hQ,hV⟩ := s.separate hf hn hu (by rw [pow_one];exact hs.second.1)
    (by decide : 2+4 = 6) (by decide : 9+5*1 = 14)
  exact separated r s h hQ hV he

end J2.FourteenB
