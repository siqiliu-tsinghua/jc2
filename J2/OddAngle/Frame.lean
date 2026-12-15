module

public import J2.OddAngle.Scale

/-! # Reducing a missing second residue to a single scalar -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial NinetyNine.Eight

variable {K : Type*} [Field K] [CharZero K] {m n k : ℕ}
    {A B S L R T U D Z s v r h b c : K[X]} {a u J t : K}

structure Frame (m : ℕ) (s v h Z : K[X]) (a : K) : Prop where
  size : 9 ≤ m
  upper : m ≤ 13
  degree : s.natDegree = m-1
  low : Cap v (m-5)
  small : Cap h (m-9)
  bound : Cap Z (m+1)
  zero : 3*s.eval 0+6*v.eval 0+h.eval 0 = 0
  relation : X^2*(s*h-3*v^2)+s+3*v+h = C a
  identity : 4*X^2*Z = 4*X^2*s^2*C a+8*(C a*s)+12*(C a*v)+h^2-2*(h*s)+s^2+4*(X^2*v^3)

omit [CharZero K] in
theorem remove_X (p : K[X]) (hp : p.eval 0 = 0) : ∃ q, p = X*q := by
  exact X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hp])

theorem frame (g : Expansion S L R D Z m (m-1)) (hm : 9 ≤ m) (hm' : m ≤ 13)
    (hs : S.eval 0 = 0) (hr : R.eval 0 = 0) (hv : Cap (X*L-S) (m-4)) :
    ∃ s v h a, Frame m s v h Z a := by
  obtain ⟨s,rfl⟩ := remove_X _ hs
  obtain ⟨r,rfl⟩ := remove_X _ hr
  let v := L-s
  let h := 2*(X^2*r)-3*s-6*v
  let q := X^2*D+s+3*v+h
  have hL : L = s+v := by unfold v; ring
  have hx : Cap (X:K[X]) 1 := natDegree_X.le
  have hd : s.natDegree = m-1 := by
    have hh := g.degree
    rw [natDegree_mul X_ne_zero (by rintro rfl; simp at hh; omega),natDegree_X] at hh
    omega
  have hS : Cap s (m-1) := hd.le
  have hV : Cap v (m-5) := by
    have hu : Cap (X*v) (m-4) := by rwa [show X*v = X*L-X*s by unfold v; ring]
    exact (hu.factor natDegree_X (by decide)).trans (by omega)
  have hD : D = s*h-3*v^2 := by rw [g.eqn,hL]; unfold h; ring
  have hD' : Cap D (m-3) := g.diff.trans (by omega)
  have hH : Cap h (m-9) := by
    have hh : Cap (s*h) (2*(m-5)) := by
      rw [show s*h = D+3*v^2 by linear_combination -hD]
      exact (hD'.add ((hV.pow 2).scale 3)).trans (by omega)
    exact (hh.factor hd (by omega)).trans (by omega)
  have he : 4*X^2*Z = 4*X^2*s^2*q+8*(q*s)+12*(q*v)+h^2-2*(h*s)+s^2+4*(X^2*v^3) := by
    unfold q
    rw [g.identity,hL,hD]
    unfold h
    ring
  have hq : Cap q (m-1) := by
    exact (((((hx.pow 2).mul hD').add hS).add (hV.scale 3)).add hH).trans (by omega)
  have hq' : Cap q 0 := by
    have hh : Cap (4*(X^2*s^2)*q) (2*m) := by
      rw [show 4*(X^2*s^2)*q = 4*(X^2*Z)-8*(q*s)-12*(q*v)-h^2+2*(h*s)-s^2-4*(X^2*v^3)
        by linear_combination -he]
      exact (((((((((hx.pow 2).mul g.bound).scale 4).sub ((hq.mul hS).scale 8)).sub
        ((hq.mul hV).scale 12)).sub (hH.pow 2)).add ((hH.mul hS).scale 2)).sub
        (hS.pow 2)).sub (((hx.pow 2).mul (hV.pow 3)).scale 4)).trans (by omega)
    have hg : (4*(X^2*s^2)).natDegree = 2*m := by
      rw [← map_ofNat (C : K →+* K[X]) 4,natDegree_C_mul (by norm_num),
        natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (by intro e; simp [e] at hd; omega)),
        natDegree_X_pow,natDegree_pow,hd]
      omega
    exact (hh.factor hg (by omega)).trans (by omega)
  have hc := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 from Nat.eq_zero_of_le_zero hq')
  rw [hc] at he
  refine ⟨s,v,h,q.coeff 0,hm,hm',hd,hV,hH,g.bound,?_,?_,he⟩
  · simp [h]
  · exact (show _ = q by unfold q; rw [hD]).trans hc

variable (g : Frame m s v h Z a)
include g

omit [CharZero K] in
theorem Frame.gap :
    Cap (s^2*(4*(C a*X^2)+1)+4*(X^2*v^3)) (m+3) := by
  have hm := g.size
  have hm' := g.upper
  have hx : Cap (X:K[X]) 1 := natDegree_X.le
  have ha : Cap (C a) 0 := by simp [Cap]
  have hs : Cap s (m-1) := g.degree.le
  rw [show s^2*(4*(C a*X^2)+1)+4*(X^2*v^3) =
    4*(X^2*Z)-8*(C a*s)-12*(C a*v)-h^2+2*(h*s) by linear_combination -g.identity]
  exact (((((((hx.pow 2).mul g.bound).scale 4).sub ((ha.mul hs).scale 8)).sub
    ((ha.mul g.low).scale 12)).sub (g.small.pow 2)).add
    ((g.small.mul hs).scale 2)).trans (by omega)

omit g [CharZero K] in
theorem match_degree {p q : K[X]} (h : Cap (p+q) n) (hp : n < p.natDegree) :
    q.natDegree = p.natDegree := by
  have hb : (p+q).natDegree < p.natDegree := lt_of_le_of_lt h hp
  by_contra hn
  rcases lt_or_gt_of_ne hn with hq|hq
  · rw [natDegree_add_eq_left_of_natDegree_lt hq] at hb
    exact hb.false
  rw [natDegree_add_eq_right_of_natDegree_lt hq] at hb
  exact hq.not_ge hb.le

theorem Frame.sizes :
    ((m = 11 ∧ a = 0) ∨ (m = 13 ∧ a ≠ 0)) ∧ v.natDegree = m-5 := by
  classical
  have hm := g.size
  have hm' := g.upper
  have hs := g.degree
  have hn : s ≠ 0 := by intro e; simp [e] at hs; omega
  have hh : (4*(C a*X^2)+1).natDegree = if a = 0 then 0 else 2 := by
    split_ifs with ha
    · simp [ha]
    have he : (4*(C a*X^2)).natDegree = 2 := by
      rw [← map_ofNat (C : K →+* K[X]) 4,natDegree_C_mul (by norm_num),
        natDegree_C_mul ha,natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [he,natDegree_one]; decide),he]
  have h₁ : (s^2*(4*(C a*X^2)+1)).natDegree = 2*(m-1)+(if a = 0 then 0 else 2) := by
    rw [natDegree_mul (pow_ne_zero _ hn) (by
      intro hz
      exact one_ne_zero (α := K) (by simpa using congrArg (fun p : K[X] => p.eval 0) hz)),
      hh,natDegree_pow,hs]
  have h₂ := match_degree g.gap (by rw [h₁]; split <;> omega)
  rw [h₁] at h₂
  have h₃ : v ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 3 ≠ 0),mul_zero,mul_zero,natDegree_zero] at h₂
    omega
  rw [← map_ofNat (C : K →+* K[X]) 4,natDegree_C_mul (by norm_num),
    natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h₃),natDegree_X_pow,
    natDegree_pow] at h₂
  have : v.natDegree ≤ m-5 := g.low
  split_ifs at h₂ with e
  · exact ⟨Or.inl ⟨by omega,e⟩,by omega⟩
  exact ⟨Or.inr ⟨by omega,e⟩,by omega⟩

end J2.OddAngle
