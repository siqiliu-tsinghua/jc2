module

public import J2.TwoTen.Nine.Division

/-! # A polynomial expansion of the two top square-root coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Nine
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K]
  {A S T L R D Z : Polynomial K} {k n : ℕ}

structure Expansion (S L R D Z : Polynomial K) (k : ℕ) : Prop where
  degree : S.natDegree = 9
  low : Cap L k
  rest : Cap R (2*k-9)
  diff : Cap D (3*k-18)
  bound : Cap Z 10
  eqn : D = 2*S*R-3*L^2
  identity : Z = (S^2+3*L)*D+L^3+R^2

theorem unscale (h : Cap (2*R) n) : Cap R n := by
  unfold Cap at *
  rwa [← map_ofNat (C : K →+* Polynomial K) 2,natDegree_C_mul (by norm_num)] at h

theorem expansion (ha : A.natDegree = 18) (hs : S.natDegree = 9) (ht : Cap T (9+k))
    (hk : 6 ≤ k) (hk' : k ≤ 8)
    (hb : Cap Z 10) (hz : Z = (A*S+T)^2-A^3) :
    ∃ L R D, A = S^2+2*L ∧ T = S*L+R ∧ Expansion S L R D Z k := by
  have hA : Cap A 18 := ha.le
  have hS : Cap S 9 := hs.le
  obtain ⟨L,hl⟩ : (2 : Polynomial K) ∣ A-S^2 := by
    have hh : IsUnit (2:Polynomial K) := by
      rw [← map_ofNat (C : K →+* Polynomial K) 2,isUnit_C,isUnit_iff_ne_zero]
      norm_num
    exact hh.dvd
  have hL : Cap L k := by
    have he : A^2*(2*L) = 2*(A*S*T)+T^2-Z := by rw [hz,← hl]; ring
    have h₁ : Cap (A^2*(2*L)) (36+k) := by
      rw [he]
      exact (((((hA.mul hS).mul ht).scale 2).add (ht.pow 2)).sub hb).trans (by omega)
    exact unscale ((h₁.factor (by rw [natDegree_pow,ha]) (by decide)).trans (by omega))
  let R := T-S*L
  have hR' : Cap R (9+k) := (ht.sub (hS.mul hL)).trans (by omega)
  have h₁ : A = S^2+2*L := by linear_combination hl
  have h₂ : T = S*L+R := by unfold R; ring
  let D := 2*S*R-3*L^2
  have he : Z = (S^2+3*L)*D+L^3+R^2 := by
    rw [hz,h₁,h₂]
    unfold D
    ring
  have hR : Cap R (2*k-9) := by
    have h₃ : S^3*(2*R) = Z+3*(S^2*L^2)-6*(S*L*R)+8*L^3-R^2 := by
      rw [he]; unfold D; ring
    have h₄ : Cap (S^3*(2*R)) (18+2*k) := by
      rw [h₃]
      exact (((((hb.add (((hS.pow 2).mul (hL.pow 2)).scale 3)).sub
        (((hS.mul hL).mul hR').scale 6)).add ((hL.pow 3).scale 8)).sub
        (hR'.pow 2))).trans (by omega)
    exact unscale ((h₄.factor (by rw [natDegree_pow,hs]) (by decide)).trans (by omega))
  have hD' : Cap D (2*k) := by
    unfold D
    rw [mul_assoc]
    exact (((hS.mul hR).scale 2).sub ((hL.pow 2).scale 3)).trans (by omega)
  have hD : Cap D (3*k-18) := by
    have h₃ : S^2*D = Z-3*(L*D)-L^3-R^2 := by rw [he]; ring
    have h₄ : Cap (S^2*D) (3*k) := by
      rw [h₃]
      exact (((hb.sub ((hL.mul hD').scale 3)).sub (hL.pow 3)).sub (hR.pow 2)).trans (by omega)
    exact h₄.factor (by rw [natDegree_pow,hs]) (by decide)
  exact ⟨L,R,D,h₁,h₂,hs,hL,hR,hD,hb,rfl,he⟩

theorem Expansion.lower (h : Expansion S L R D Z 6) : Cap L 5 := by
  have hl : Cap L 6 := h.low
  have hr : Cap R 3 := h.rest
  have hd : Cap D 0 := h.diff
  have hs : Cap S 9 := h.degree.le
  have he := h.eqn
  by_contra hgt
  have h₁ : L.natDegree = 6 := by unfold Cap at hgt; omega
  have h₂ : L^3*(9*(D*L)+4*R^2) =
      4*(R^2*Z)-D^3-6*(D^2*L^2)-12*(R^2*L*D)-4*R^4 := by
    rw [h.identity,he]
    ring
  have h₃ : Cap (L^3*(9*(D*L)+4*R^2)) 16 := by
    rw [h₂]
    exact (((((((hr.pow 2).mul h.bound).scale 4).sub (hd.pow 3)).sub
      (((hd.pow 2).mul (hl.pow 2)).scale 6)).sub
      ((((hr.pow 2).mul hl).mul hd).scale 12)).sub ((hr.pow 4).scale 4)).trans (by decide)
  have hv := h₃.zero_factor (m := 18) (by rw [natDegree_pow,h₁]) (by decide)
  have hR : Cap R 0 := by
    by_cases hn : D = 0
    · simp only [hn,zero_mul,mul_zero,zero_add] at hv
      have hh := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv).resolve_left (by norm_num))
      simp [Cap,hh]
    have hdiv : R ∣ 81*D^3 := by
      refine ⟨162*D^2*S-48*R^3,?_⟩
      linear_combination 81*D^2*he-3*(9*D*L-4*R^2)*hv
    have hn' := mul_ne_zero (by norm_num : (81:Polynomial K) ≠ 0) (pow_ne_zero 3 hn)
    exact (natDegree_le_of_dvd hdiv hn').trans ((hd.pow 3).scale 81)
  have h₄ : Cap (3*L^2) 9 := by
    rw [show 3*L^2 = 2*(S*R)-D by linear_combination he]
    exact ((hs.mul hR).scale 2).sub hd
  unfold Cap at h₄
  rw [← map_ofNat (C : K →+* Polynomial K) 3,natDegree_C_mul (by norm_num),
    natDegree_pow,h₁] at h₄
  omega

/-- This is the nonvanishing of the fifth coefficient in the expansion of
the square root in powers of X⁻². -/
theorem fifth {B : Polynomial K} {u J : K} (h : EndForm 2 3 9 2 A B u J) (hn : J ≠ 0)
    (ht : T.degree < 18) (hh : A ∣ B-T) : T.coeff 17 ≠ 0 := by
  intro hv
  obtain ⟨S,he⟩ := hh
  obtain ⟨hs,_,ho⟩ := quotient h ht he
  obtain ⟨hz,hz'⟩ := drop h hn
  have he' : B = A*S+T := sub_eq_iff_eq_add.mp he
  obtain ⟨L,R,D,_,hr,hsys⟩ := expansion (k := 6) h.da hs (low ht ho hv) (by decide)
    (by decide) hz' (by rw [he'])
  have h₁ : Cap T 14 := by
    rw [hr]
    exact ((show Cap S 9 from hs.le).mul hsys.lower).add hsys.rest
  exact NinetyNine.Eight.compare (m := 9) (l := 5) (by decide) (by decide)
    (by decide) h.da hs h₁ hz' hz (by rw [he'])

end J2.TwoTen.Nine
