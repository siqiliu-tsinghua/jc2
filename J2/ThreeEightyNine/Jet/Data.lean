module

public import J2.ThreeEightyNine.Jet.Cubic

/-! # The normalized scalar system and the ten necessary equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c d e t y z w δ m : K}
    {F L W U V D : K[X]}

def leg (t : K) := 1-t^2
def arm (t : K) := 2*t
def den (t : K) := 1+t^2
def disc (t : K) := leg t*arm t*den t
def middle (t : K) := den t^2
def last (t : K) := leg t^2
def shape (t : K) := cubic 0 (middle t) (last t)
def lead (m t : K) := leg t+arm t-m*den t
def slope (m t x : K) :=
  2*x*lead m t-arm t*(middle t+last t)-leg t*last t+m*den t*middle t

def cross (a b c s y z : K) : Prop := y*z = -s*((b-c)*y+(a-c)*z)

structure Mixed (m t y z w : K) : Prop where
  yz : cross 0 (middle t) (last t) (lead m t) y z
  yw : cross 0 (last t) (middle t) (lead m t) y w
  zw : cross (middle t) (last t) 0 (lead m t) z w

structure Reads (m t y z w : K) (L : K[X]) : Prop where
  first : Reading 0 (middle t) (last t) (disc t) (den t*leg t) (slope m t 0+y) L
  second : Reading (middle t) (last t) 0 (disc t) (den t*arm t)
    (slope m t (middle t)+z) L
  third : Reading (last t) 0 (middle t) (disc t) (m*arm t*leg t)
    (slope m t (last t)+w) L

/-- The normal form over the residue field. -/
structure Input (m t y z w : K) (L W : K[X]) : Prop where
  sep : disc t ≠ 0
  mixed : Mixed m t y z w
  reads : Reads m t y z w L
  nine : L.natDegree ≤ 9
  ten : W.natDegree ≤ 10
  clock : clockOp (shape t) L W = C (13*disc t^15)

theorem legs (h : disc t ≠ 0) : leg t ≠ 0 ∧ arm t ≠ 0 ∧ den t ≠ 0 := by
  simpa [disc,mul_eq_zero,and_assoc] using h

theorem split_sites (h : disc t ≠ 0) :
    (0:K) ≠ middle t ∧ middle t ≠ last t ∧ last t ≠ 0 := by
  obtain ⟨hl,hr,hv⟩ := legs h
  have he : middle t-last t = arm t^2 := by unfold middle last den leg arm; ring
  exact ⟨(pow_ne_zero 2 hv).symm,sub_ne_zero.mp (he.symm ▸ pow_ne_zero 2 hr),pow_ne_zero 2 hl⟩

def small (a b c d : K) := C a+X*(C b+X*(C c+X*C d))

theorem small_eq {A : K[X]} (h : A.natDegree ≤ 3) :
    A = small (A.coeff 0) (A.coeff 1) (A.coeff 2) (A.coeff 3) := by
  ext n
  by_cases hn : n ≤ 3
  · interval_cases n <;> simp [small,coeff_add,coeff_X_mul]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp [small,coeff_add,show 4+n = n+1+1+1+1 by omega,coeff_X_mul]

theorem Input.lift [CharP K 1789] (h : Input m t y z w L W)
    (g : Reads m t y z w U) (hu : U.natDegree ≤ 5) :
    ∃ a b c d, L = U+shape t^2*small a b c d := by
  obtain ⟨hab,hbc,hca⟩ := split_sites h.sep
  have hi := combine_dvd hab hbc hca
    (h.reads.first.agree g.first h.sep hab hca.symm)
    (h.reads.second.agree g.second h.sep hbc hab.symm)
    (h.reads.third.agree g.third h.sep hca hbc.symm)
  obtain ⟨A,ha,hA⟩ := lift_cubic (degree_cubic _ _ _) h.nine hu hi
  exact ⟨_,_,_,_,by rw [hA,small_eq ha]; rfl⟩

theorem Input.coefficients [CharP K 1789] (h : Input m t y z w L W)
    (hv : V.natDegree ≤ 11)
    (he : clockOp (shape t) L V = C (13*disc t^30)+shape t^4*D) :
    V.coeff 11 = 0 ∧ D = 0 := by
  have hn : (13:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=13) (by decide) (by decide))
  rw [show (13:K)*disc t^30 = disc t^15*(13*disc t^15) by ring] at he
  obtain ⟨hv',hd⟩ := determine (degree_cubic _ _ _) (mul_ne_zero hn (pow_ne_zero 15 h.sep))
    h.clock h.ten hv he
  rw [hv']
  exact ⟨coeff_eq_zero_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
    (h.ten.trans_lt (by decide))),hd⟩

end J2.ThreeEightyNine.Jet
