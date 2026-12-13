module

public import J2.Primitive.Column
public import J2.Sieve.Grid

/-! # A numerical necessary test from the degree and two known multiplicities -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {z : K}
  {r s g M B u v D c k m : ℕ}

open Polynomial in
theorem Primitive.rigid (hr : 0 < r) (hd : 0 < D) {p : Polynomial K} {a : K}
    (hp : p ≠ 0) (hdeg : p.natDegree = r*B) (hb : 0 < B)
    (hk : p.rootMultiplicity 0 = r*k) (hm : p.rootMultiplicity a = r*m)
    (hc : D.Coprime (B.gcd (k.gcd m))) : Rigid r D p := by
  intro A f hf h
  have hpos := mul_pos (Nat.cast_pos.mpr hr : 0 < (r:ℤ)) (Nat.cast_pos.mpr hd)
  have hpos' : 0 < p.natDegree := hdeg ▸ Nat.mul_pos hr hb
  have hh {l n : ℕ} (he : (r:ℤ)*D*l = A*(r*n:ℕ)) : D ∣ n*A.natAbs := by
    have he' : (n:ℤ)*A = D*(l:ℤ) := by
      rw [Nat.cast_mul] at he
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r:ℤ) ≠ 0)
      linear_combination -he
    have hh := Int.natAbs_dvd_natAbs.mpr (show (D:ℤ) ∣ (n:ℤ)*A from ⟨_,he'⟩)
    simpa [Int.natAbs_mul] using hh
  have h₁ := h.degrees hpos hp hf hpos'
  have h₂ := h.orders hpos hp hf hpos' 0
  have h₃ := h.orders hpos hp hf hpos' a
  rw [hdeg] at h₁
  rw [hk] at h₂
  rw [hm] at h₃
  have hx := Nat.dvd_gcd (hh h₁) (Nat.dvd_gcd (hh h₂) (hh h₃))
  rw [Nat.gcd_mul_right,Nat.gcd_mul_right] at hx
  exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hc.dvd_of_dvd_mul_left hx))

variable [IsAlgClosed K]

open Polynomial in
omit [IsAlgClosed K] in
theorem Branch.rigid (h : Branch P Q H z g r s M B u v D c k) {a : K}
    (ha : (col H).rootMultiplicity a = k)
    (hc : D.Coprime (B.gcd (k.gcd ((col H).rootMultiplicity 0)))) :
    Primitive.Rigid r D (border (centerFace (mixed u v) (↑(r*D:ℕ)) 1 a P)) := by
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  rw [centerFace_border h.leading_left.bound he]
  have hn := mt (comp_X_add_C_eq_zero_iff (t := a)).mp h.col_ne
  have ht := mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero r hn)
  refine Primitive.rigid h.degrees.left_pos h.edge.dp (a := -a) ht ?_
    (by have := h.edge.height; omega) ?_ ?_ hc
  · rw [natDegree_C_mul hp,natDegree_pow,natDegree_comp,h.col_degree,natDegree_X_add_C,mul_one]
  · rw [rootMultiplicity_mul ht,rootMultiplicity_C,zero_add,order_pow hn,
      order_comp h.col_ne (by simp),eval_add,eval_X,eval_C,zero_add,ha]
  · rw [rootMultiplicity_mul ht,rootMultiplicity_C,zero_add,order_pow hn,
      order_comp h.col_ne (by simp),eval_add,eval_X,eval_C,neg_add_cancel]

namespace Sieve

def Edge.rigidTest (w : Edge) (r s : ℕ) : Bool :=
  terminal r s w.D w.c w.k || someUpTo w.B fun m =>
    decide (w.D ≤ w.u*m ∧ w.c*m ≤ w.D ∧ w.v ∣ w.u*m-w.D ∧
      ¬ w.D.Coprime (w.B.gcd (w.k.gcd m)))

def Candidate.rigid (w : Candidate) : Bool :=
  w.shape.edge.rigidTest w.shape.r w.shape.s

def rigidCases (lo hi : ℕ) := (gridCases lo hi).filter Candidate.rigid

end Sieve

open Sieve

theorem Branch.rigidTest (h : Branch P Q H z g r s M B u v D c k) :
    Sieve.Edge.rigidTest ⟨M,B,u,v,D,c,k⟩ r s = true := by
  rw [Sieve.Edge.rigidTest,Bool.or_eq_true]
  let m := (col H).rootMultiplicity 0
  by_cases hx : D.Coprime (B.gcd (k.gcd m))
  · obtain ⟨a,_,ha⟩ := h.col_lift
    have hc : c < (r+s)*D := by
      have hh := Nat.le_mul_of_pos_left D (Nat.add_pos_left h.degrees.left_pos s)
      have := h.edge.sum
      have := h.edge.pos
      have := h.edge.slope
      have := h.edge.lower
      omega
    exact .inl ((h.col_chart_at ha).rigid_test hc (h.rigid ha hx))
  have hm : m ≤ B := (order_le_degree _ _).trans_eq h.col_degree
  refine .inr (someUpTo_of hm (decide_eq_true ⟨h.col_zero.1,h.col_zero.2,?_,hx⟩))
  have hv : m = (col H).natTrailingDegree := row_order_zero _
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr h.col_ne)
  have hw := wt_eq_of_mem h.homogeneous hd
  rw [wt_mixed,← Nat.cast_mul,← Nat.cast_mul,he,← hv] at hw
  exact ⟨d 0,by dsimp; omega⟩

theorem MinBad.rigid_candidate {lo hi : ℕ} (h : MinBad P Q)
    (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ F G H : Plane K, ∃ (z : K) (g r s M B u v D c k : ℕ),
      Branch F G H z g r s M B u v D c k ∧
      (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Candidate) ∈ rigidCases lo hi ∧
      F.totalDegree = P.totalDegree ∧ G.totalDegree = Q.totalDegree := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hw,hf,hg⟩ := h.grid_candidate hl hh
  exact ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,List.mem_filter.mpr ⟨hw,hb.rigidTest⟩,hf,hg⟩

end J2
