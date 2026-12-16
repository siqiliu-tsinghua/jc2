module

public import J2.TwentyThree.First
public import J2.TwentyThree.Second
public import J2.TwentyThree.Square
public import J2.TwentyThree.Unit
public import J2.Seventeen.Normal

/-! # Two nonzero jet expressions for every reduced pair -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Check

variable {K : Type*} [Field K] [CharP K 19] {f g l A B S T : K[X]}

def point (a b : K) (n : ℕ) := if n = 2 then a else b

omit [CharP K 19] in
theorem coord (a b : K) :
    value (point a b) 2 = a ∧ value (point a b) 3 = b ∧ value (point a b) 9 = b^2 := by
  rw [show 9 = 3*3 by rfl,value_mul,value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 3)]
  simp [point,sq]

omit [CharP K 19] in
theorem origin {a b : K} (h : value (point a b) 2 = 0 ∧ value (point a b) 3 = 0) :
    a = 0 ∧ b = 0 := by rwa [(coord a b).1,(coord a b).2.1] at h

theorem Quadratics.check [IsAlgClosed K] (q : Quadratics f g l A B) (hs : S.coeff 0 = 1)
    (hr : Agree 11 (S^2) f) : Both S := by
  by_contra hn
  obtain ⟨ha,hb⟩ := q.bounds
  obtain ⟨T,ht,he,hd,hc⟩ := q.factors
  apply q.live
  rw [he]
  have hA := Seventeen.quad_of_degree q.a0 ha
  rcases hc with he'|⟨U,V,hu,hv,h₁,h₂⟩
  · subst B
    by_cases hl : A.natDegree ≤ 1
    · let a := A.coeff 1
      let b := T.coeff 2
      have hx : A = 1+C a*X := Seventeen.lin_of_degree q.a0 hl
      have hy : T = 1+C a*X+C b*X^2 := by
        have := Seventeen.quad_of_degree ht hb
        rwa [← q.linear] at this
      obtain ⟨p,hp⟩ := read (s := First.left) (t := First.right) (σ := point a b) q ht he hs hr
        (by simp [Normal,First.left,quad,Check.eval,(coord a b).1,hx])
        (by simp [Normal,First.right,quad,Check.eval,(coord a b).1,(coord a b).2.1,hy]) hn
      obtain ⟨hz,hz'⟩ := origin (First.vanish p hp)
      rw [hx,hy,hz,hz']; simp
    let a := A.coeff 1
    let b := A.coeff 2
    have hx : A = 1+C a*X+C b*X^2 := hA
    have hy : T = 1+C a*X := by
      have := Seventeen.lin_of_degree ht (by omega)
      rwa [← q.linear] at this
    obtain ⟨p,hp⟩ := read (s := Second.left) (t := Second.right) (σ := point a b) q ht he hs hr
      (by simp [Normal,Second.left,quad,Check.eval,(coord a b).1,(coord a b).2.1,hx])
      (by simp [Normal,Second.right,quad,Check.eval,(coord a b).1,hy]) hn
    obtain ⟨hz,hz'⟩ := origin (Second.vanish p hp)
    rw [hx,hy,hz,hz']; simp
  rw [h₂,natDegree_pow] at hd
  by_cases hl : A.natDegree ≤ 1
  · let a := A.coeff 1
    let b := V.coeff 1
    have hx : A = 1+C a*X := Seventeen.lin_of_degree q.a0 hl
    have hy : T = (1+C b*X)^2 := by rw [h₂,Seventeen.lin_of_degree hv (by omega)]; rfl
    obtain ⟨p,hp⟩ := read (s := Square.left) (t := Square.right) (σ := point a b) q ht he hs hr
      (by simp [Normal,Square.left,quad,Check.eval,(coord a b).1,hx])
      (by simp [Normal,Square.right,quad,Check.eval,(coord a b).2.1,(coord a b).2.2,hy,
        map_mul,map_pow,map_ofNat]; ring) hn
    obtain ⟨hz,hz'⟩ := origin (Square.vanish p hp)
    rw [hx,hy,hz,hz']; simp
  let a := A.coeff 1
  let b := A.coeff 2
  have hx : A = 1+C a*X+C b*X^2 := hA
  have hy : T = 1 := by
    rw [h₂,eq_C_of_natDegree_eq_zero (by omega : V.natDegree = 0),hv,map_one,one_pow]
  obtain ⟨p,hp⟩ := read (s := Unit.left) (t := Unit.right) (σ := point a b) q ht he hs hr
    (by simp [Normal,Unit.left,quad,Check.eval,(coord a b).1,(coord a b).2.1,hx])
    (by simp [Normal,Unit.right,quad,Check.eval,hy]) hn
  obtain ⟨hz,hz'⟩ := origin (Unit.vanish p hp)
  rw [hx,hy,hz,hz']; simp

end J2.TwentyThree
