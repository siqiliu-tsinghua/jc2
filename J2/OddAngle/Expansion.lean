module

public import J2.OddAngle.Division

/-! # Degree bounds for three successive polynomial comparisons -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K]
  {A S T L R D Z : Polynomial K} {m k n : ℕ}

structure Expansion (S L R D Z : Polynomial K) (m k : ℕ) : Prop where
  degree : S.natDegree = m
  low : Cap L k
  rest : Cap R (2*k-m)
  diff : Cap D (3*k-2*m)
  bound : Cap Z (m+1)
  eqn : D = 2*S*R-3*L^2
  identity : Z = (S^2+3*L)*D+L^3+R^2

theorem unscale (h : Cap (2*R) n) : Cap R n := by
  unfold Cap at *
  rwa [← map_ofNat (C : K →+* Polynomial K) 2,natDegree_C_mul (by norm_num)] at h

theorem expansion (ha : A.natDegree = (2*m)) (hs : S.natDegree = m) (ht : Cap T (m+k))
    (hm : 0 < m) (hk : 2*m ≤ 3*k) (hk' : k ≤ m)
    (hb : Cap Z (m+1)) (hz : Z = (A*S+T)^2-A^3) :
    ∃ L R D, A = S^2+2*L ∧ T = S*L+R ∧ Expansion S L R D Z m k := by
  have hA : Cap A (2*m) := ha.le
  have hS : Cap S m := hs.le
  obtain ⟨L,hl⟩ : (2 : Polynomial K) ∣ A-S^2 := by
    have hh : IsUnit (2:Polynomial K) := by
      rw [← map_ofNat (C : K →+* Polynomial K) 2,isUnit_C,isUnit_iff_ne_zero]
      norm_num
    exact hh.dvd
  have hL : Cap L k := by
    have he : A^2*(2*L) = 2*(A*S*T)+T^2-Z := by rw [hz,← hl]; ring
    have h₁ : Cap (A^2*(2*L)) (4*m+k) := by
      rw [he]
      exact (((((hA.mul hS).mul ht).scale 2).add (ht.pow 2)).sub hb).trans (by omega)
    exact unscale ((h₁.factor (by rw [natDegree_pow,ha]) (by omega)).trans (by omega))
  let R := T-S*L
  have hR' : Cap R (m+k) := (ht.sub (hS.mul hL)).trans (by omega)
  have h₁ : A = S^2+2*L := by linear_combination hl
  have h₂ : T = S*L+R := by unfold R; ring
  let D := 2*S*R-3*L^2
  have he : Z = (S^2+3*L)*D+L^3+R^2 := by
    rw [hz,h₁,h₂]
    unfold D
    ring
  have hR : Cap R (2*k-m) := by
    have h₃ : S^3*(2*R) = Z+3*(S^2*L^2)-6*(S*L*R)+8*L^3-R^2 := by
      rw [he]; unfold D; ring
    have h₄ : Cap (S^3*(2*R)) (2*m+2*k) := by
      rw [h₃]
      exact (((((hb.add (((hS.pow 2).mul (hL.pow 2)).scale 3)).sub
        (((hS.mul hL).mul hR').scale 6)).add ((hL.pow 3).scale 8)).sub
        (hR'.pow 2))).trans (by omega)
    exact unscale ((h₄.factor (by rw [natDegree_pow,hs]) (by omega)).trans (by omega))
  have hD' : Cap D (2*k) := by
    unfold D
    rw [mul_assoc]
    exact (((hS.mul hR).scale 2).sub ((hL.pow 2).scale 3)).trans (by omega)
  have hD : Cap D (3*k-2*m) := by
    have h₃ : S^2*D = Z-3*(L*D)-L^3-R^2 := by rw [he]; ring
    have h₄ : Cap (S^2*D) (3*k) := by
      rw [h₃]
      exact (((hb.sub ((hL.mul hD').scale 3)).sub (hL.pow 3)).sub (hR.pow 2)).trans (by omega)
    exact (h₄.factor (by rw [natDegree_pow,hs]) (by omega)).trans (by omega)
  exact ⟨L,R,D,h₁,h₂,hs,hL,hR,hD,hb,rfl,he⟩

theorem Expansion.lower (h : Expansion S L R D Z m k)
    (hk : 2*m ≤ 3*k) (hk' : 5*k < 4*m) (hu : k+1 < m)
    (hS : S.eval 0 = 0) (hR : R.eval 0 = 0) (hL : L.eval 0 ≠ 0) :
    L.natDegree < k := by
  have hl := h.low
  have hr := h.rest
  have hd := h.diff
  have he := h.eqn
  by_contra! hgt
  have h₁ : L.natDegree = k := le_antisymm hl hgt
  have h₂ : L^3*(9*(D*L)+4*R^2) =
      4*(R^2*Z)-D^3-6*(D^2*L^2)-12*(R^2*L*D)-4*R^4 := by
    rw [h.identity,he]
    ring
  have h₃ : Cap (L^3*(9*(D*L)+4*R^2)) (3*k-1) := by
    rw [h₂]
    exact (((((((hr.pow 2).mul h.bound).scale 4).sub (hd.pow 3)).sub
      (((hd.pow 2).mul (hl.pow 2)).scale 6)).sub
      ((((hr.pow 2).mul hl).mul hd).scale 12)).sub ((hr.pow 4).scale 4)).trans (by omega)
  have hv := h₃.zero_factor (m := 3*k) (by rw [natDegree_pow,h₁]) (by omega)
  rw [he] at hv
  have hg := congrArg (fun p : Polynomial K => p.eval 0) hv
  simp [hS,hR,hL] at hg

variable {B : Polynomial K} {u J : K}

/-- The ordinary residue is nonzero for the odd terminal masses up to 13. -/
theorem first (h : EndForm 2 3 m 2 A B u J) (hn : J ≠ 0)
    (hm : 5 ≤ m) (hm' : m ≤ 13) (ho : m%2 = 1)
    (ht : T.degree < 2*m) (hh : A ∣ B-T) : T.coeff (2*m-1) ≠ 0 := by
  intro hv
  obtain ⟨S,he⟩ := hh
  obtain ⟨hs,_,ho'⟩ := quotient ho h ht he
  have hj : 2*A*derivative B-3*B*derivative A = C J := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using h.eqn
  have hl := low (by omega) ht ho' hv
  let k := T.natDegree-m
  have hk : 2*m ≤ 3*k := by
    by_contra! hu
    apply no_short_bound (m := m) (l := (2*m-1)/3) (by omega) (by omega) (by omega)
      h.da h.db hn hj _ ⟨S,he⟩
    unfold k at hu
    omega
  have hv' : k ≤ m-3 := by unfold k; unfold Cap at hl; omega
  have hk' : T.natDegree = m+k := by unfold k at *; omega
  obtain ⟨_,hz⟩ := h.power_gap (by decide) (by decide) (by omega) hn
  rw [h.da,h.db] at hz
  have he' : B = A*S+T := sub_eq_iff_eq_add.mp he
  obtain ⟨L,R,D,ha,hr,g⟩ := expansion h.da hs hk'.le (by omega) hk (by omega)
    (show Cap (B^2-A^3) (m+1) by unfold Cap; omega) (by rw [he'])
  have hB := odd_zero (reflection ho h).2
  have hS := odd_zero (odd_division (by omega) (reflection ho h).1
    (reflection ho h).2 h.da ht he).1
  have hR : R.eval 0 = 0 := by simpa [hr,hS] using odd_zero ho'
  have hL : L.eval 0 ≠ 0 := by
    intro he
    have hj' := congrArg (fun p : Polynomial K => p.eval 0) hj
    simp [hB,ha,hS,he] at hj'
    exact hn hj'.symm
  have hc := g.lower hk (by omega) (by omega) hS hR hL
  have h₀ := (show Cap S m from hs.le).mul (show Cap L (k-1) by unfold Cap; omega)
  have h₁ := h₀.add g.rest
  rw [← hr] at h₁
  unfold Cap at h₁
  omega

end J2.OddAngle
