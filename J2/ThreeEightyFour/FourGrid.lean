module

public import J2.ThreeEightyFour.FourOrbit
public import J2.Residue.PowerEquality
public import J2.Local.Change

/-! # The two weighted sections of the cubic coordinate -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}

def raise (e : ℕ) := reindex (K := K) (dir 3 (-2)) (4*e:ℕ) 0

theorem raise_entry (hp : Bound (dir 3 (-2)) P ↑(4*e:ℕ)) (he : 4*e + 2*j = m + 3*i) :
    entry (raise e P) m i = entry P i j := by
  rw [raise,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx (↑(4*e:ℕ)-((d 0:ℤ)*3+d 1*(-2))).toNat (d 0) = idx m i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']


structure Table (P : Plane K) (e : ℕ) : Prop where
  monic : MonicY P (4*e)
  top : Bound (dir 3 11) P ↑(44*e:ℕ)
  side : Bound (dir 1 3) P ↑(14*e:ℕ)
  low : ∀ i j, i+3*j < 4*e → entry P i j = 0
  parity : ∀ i j, entry P i j ≠ 0 → 2 ∣ i+j
  lead : entry P (11*e) e ≠ 0

theorem Shape.grid (h : Shape P e) :
    ∃ d : K, d ≠ 0 ∧ Table (C d*raise e P) e := by
  have hs (n : Exponent) (hn : n ∈ (raise e P).support) :
      4*e ≤ n 0+3*n 1 ∧ 3*n 0+11*n 1 ≤ 44*e ∧ n 0+3*n 1 ≤ 14*e ∧ 2 ∣ n 0+n 1 := by
    obtain ⟨v,hv,rfl⟩ := reindex_hit hn
    have hx := h.tilt v hv
    have hy := h.top v hv
    have hz := h.high v hv
    rw [wt_axis] at hz
    rw [wt_dir] at hx hy ⊢
    simp only [idx_left,idx_right]
    omega
  let u := entry P (4*e) (4*e)
  have hu : u ≠ 0 := h.corner
  refine ⟨u⁻¹,inv_ne_zero hu,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · apply Bound.C_mul
    intro n hn
    have := hs n hn
    rw [wt_axis]
    omega
  · ext i
    rw [slice_coeff,entry_scale,Polynomial.coeff_one]
    by_cases hi : i = 0
    · rw [hi,raise_entry h.tilt (j := 4*e) (by omega)]
      simpa using inv_mul_cancel₀ hu
    have he : entry (raise e P) i (4*e) = 0 := by
      by_contra hz
      have := hs _ (mem_support_iff.mpr hz)
      simp only [idx_left,idx_right] at this
      omega
    simp [he,hi]
  · apply Bound.C_mul
    intro n hn
    have := hs n hn
    rw [wt_dir]
    omega
  · apply Bound.C_mul
    intro n hn
    have := hs n hn
    rw [wt_dir]
    omega
  · intro i j hl
    rw [entry_scale]
    suffices entry (raise e P) i j = 0 by simp [this]
    by_contra hn
    have := hs _ (mem_support_iff.mpr hn)
    simp only [idx_left,idx_right] at this
    omega
  · intro i j hn
    rw [entry_scale] at hn
    simpa using (hs _ (mem_support_iff.mpr (right_ne_zero_of_mul hn))).2.2.2
  rw [entry_scale,raise_entry h.tilt (j := e*5) (by omega)]
  exact mul_ne_zero (inv_ne_zero hu) h.lead

theorem raise_term (a : K) (i j : ℕ) (E : ℤ) :
    reindex (dir 3 (-2)) E 0 (C a * (x K^i*y K^j)) =
      C a*(x K^(E-((i:ℤ)*3+j*(-2))).toNat*y K^i) := by
  have he := monomial_pair (idx i j) a
  rw [idx_left,idx_right] at he
  rw [← he,reindex_term,wt_dir,idx_left,idx_right]


def block (a b c : K) := C a*x K^3+C b*x K+C c+y K

def baseForm (a b c : K) := C a*y K^3+C b*(x K^6*y K)+C c*x K^9+x K^11

theorem block_bound (a b c : K) : Bound (dir 3 (-2)) (block a b c) 9 := by
  have hx := bound_x K (dir 3 (-2))
  have hy := bound_y K (dir 3 (-2))
  have hm := (bound_C _ a).mul (hx.pow 3)
  have hn := (bound_C _ b).mul hx
  exact ((hm.add (hn.mono (by decide))).add ((bound_C _ c).mono (by decide))).add
    (hy.mono (by decide))

theorem raise_block (a b c : K) :
    reindex (dir 3 (-2)) 9 0 (block a b c) = baseForm a b c := by
  have he : block a b c = C a*(x K^3*y K^0)+C b*(x K^1*y K^0)+C c+
      C (1:K)*(x K^0*y K^1) := by simp [block]
  rw [he,map_add,map_add,map_add,raise_term,raise_term,reindex_C,raise_term]
  norm_num [baseForm]

theorem raise_jac {u v : K} (hp : Shape P 3) (hq : Shape Q 4)
    (hj : jac P Q = C J*block a b c^3) :
    localJac 12 16 (C u*raise 3 P) (C v*raise 4 Q) =
      C (u*v*(2*J))*baseForm a b c^3 := by
  have hw : dir 3 (-2) = mixed (-2) (-3) := by funext i; fin_cases i <;> rfl
  have h₁ := hp.tilt
  have h₂ := hq.tilt
  rw [hw] at h₁ h₂
  have he := reindex_mixed h₁ h₂
  rw [← hw,hj] at he
  have ht : (-(↑(-2:ℤ):Plane K))*y K*(C J*block a b c^3) =
      C (2*J)*(y K*block a b c^3) := by rw [map_mul,map_ofNat]; push_cast; ring
  have hy : reindex (dir 3 (-2)) (-2) 0 (y K) = 1 := by
    convert raise_term (1:K) 0 1 (-2) using 1 <;> norm_num
  have hmul := (bound_y K (dir 3 (-2))).reindex_mul ((block_bound a b c).pow 3) 0
  rw [(block_bound a b c).reindex_pow,raise_block,dir_one,hy,one_mul] at hmul
  rw [ht,reindex_C_mul] at he
  change localJac 12 16 (raise 3 P) (raise 4 Q) = C (2*J)*_ at he
  have hs : localJac 12 16 (C u*raise 3 P) (C v*raise 4 Q) =
      C u*C v*localJac 12 16 (raise 3 P) (raise 4 Q) := by
    simp only [localJac,radial,Derivation.leibniz,pderiv_C,smul_eq_mul]
    ring
  rw [hs,he,show (↑(4*3:ℕ):ℤ)+↑(4*4:ℕ)+ -3 = -2+↑(3:ℕ)*9 by decide,hmul]
  simp only [map_mul,mul_assoc]

theorem pair [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 96 3 4 80 16 16 3 16 13 4) :
    ∃ (E G : Plane K) (d a b c : K), Table E 3 ∧ Table G 4 ∧ d ≠ 0 ∧ a ≠ 0 ∧
      localJac 12 16 E G = C d*baseForm a b c^3 := by
  obtain ⟨U,V,h₁,h₂,j,k,l,v,hj,hk,eq⟩ := input h
  obtain ⟨r,hr,hE⟩ := h₁.grid
  obtain ⟨s,hs,hG⟩ := h₂.grid
  exact ⟨_,_,_,_,_,_,hE,hG,mul_ne_zero (mul_ne_zero hr hs) (mul_ne_zero (by norm_num) hj),
    hk,raise_jac h₁ h₂ eq⟩

end J2.ThreeEightyFour.FourOrbit
