module

public import J2.OddAngle.Expansion

/-! # Normalizing the first odd residue before testing the next one -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial Good NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {A B S L R T U D Z s v r h a b c : K[X]} {u J t : K}

omit [CharZero K] in
theorem small_difference (hm : 9 ≤ m) (hs : S.natDegree = m)
    (hl : Cap L (m-1)) (hr : Cap R (m-2)) (hu : Cap U (2*m-3))
    (he : X^2*(S*L+R)-U = (S^2+2*L)*(C t*X)) :
    Cap (X*L-C t*S) (m-4) := by
  have hx : Cap (X:K[X]) 1 := natDegree_X.le
  have ht : Cap (C t) 0 := by simp [Cap]
  have hh : Cap (X*S*(X*L-C t*S)) (2*m-3) := by
    rw [show X*S*(X*L-C t*S) = U+2*(L*C t*X)-X^2*R by linear_combination he]
    exact ((hu.add (((hl.mul ht).mul hx).scale 2)).sub ((hx.pow 2).mul hr)).trans (by omega)
  exact (hh.factor (m := 1+m) (by
    rw [natDegree_mul X_ne_zero (by intro h; simp [h] at hs; omega),natDegree_X,hs])
    (by omega)).trans (by omega)

omit [CharZero K] in
theorem rescale (g : Expansion S L R D Z m k)
    (hs : S.eval 0 = 0) (hr : R.eval 0 = 0)
    (ht : t ≠ 0) (hv : Cap (X*L-C t*S) (m-4)) :
    ∃ S L R D Z : K[X], Expansion S L R D Z m k ∧ S.eval 0 = 0 ∧
      R.eval 0 = 0 ∧ Cap (X*L-S) (m-4) := by
  let T := C t⁻¹
  have hc : Cap T 0 := by simp [Cap,T]
  have he : T*C t = 1 := by simp [T,← map_mul,ht]
  have hp {P : K[X]} {n : ℕ} (j : ℕ) (h : Cap P n) : Cap (T^j*P) n :=
    ((hc.pow j).mul h).trans (by simp)
  refine ⟨T*S,T^2*L,T^3*R,T^4*D,T^6*Z,
    ⟨by rw [show T = C t⁻¹ from rfl,natDegree_C_mul (inv_ne_zero ht),g.degree],
    hp 2 g.low,hp 3 g.rest,hp 4 g.diff,hp 6 g.bound,by rw [g.eqn]; ring,
    by rw [g.identity]; ring⟩,by simp [hs],by simp [hr],?_⟩
  rw [show X*(T^2*L)-T*S = T^2*(X*L-C t*S) by linear_combination T*S*he]
  exact hp 2 hv

/-- Normalize the nonzero first remainder coefficient to one. -/
theorem setup (g : EndForm 2 3 m 2 A B u J) (hn : J ≠ 0)
    (hm : 9 ≤ m) (hm' : m ≤ 13) (ho : m%2 = 1)
    (ht : T.degree < 2*m) (hh : A ∣ B-T)
    (hu : U.degree < 2*m) (hu' : A ∣ X^2*B-U) (hz : U.coeff (2*m-1) = 0) :
    ∃ S L R D Z : K[X], Expansion S L R D Z m (m-1) ∧ S.eval 0 = 0 ∧
      R.eval 0 = 0 ∧ Cap (X*L-S) (m-4) := by
  have hd := le_natDegree_of_ne_zero (first g hn (by omega) hm' ho ht hh)
  obtain ⟨S,he⟩ := hh
  obtain ⟨hs,hT,ho'⟩ := quotient ho g ht he
  obtain ⟨t,ht',hv,hv'⟩ := second_division (by omega) ho g ht he (le_antisymm hT hd) hu hz hu'
  have he' : B = A*S+T := sub_eq_iff_eq_add.mp he
  obtain ⟨_,hZ⟩ := g.power_gap (by decide) (by decide) (by omega) hn
  rw [g.da,g.db] at hZ
  obtain ⟨L,R,D,h₁,h₂,sys⟩ := expansion (k := m-1) g.da hs (hT.trans (by omega))
    (by omega) (by omega) (by omega) (show Cap (B^2-A^3) (m+1) by unfold Cap; omega)
    (by rw [he'])
  have hS := odd_zero (odd_division (by omega) (reflection ho g).1
    (reflection ho g).2 g.da ht he).1
  have hR : R.eval 0 = 0 := by simpa [h₂,hS] using odd_zero ho'
  rw [h₁,h₂] at hv
  exact rescale sys hS hR ht' (small_difference hm hs sys.low
    (sys.rest.trans (by omega)) hv' hv)

end J2.OddAngle
