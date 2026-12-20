module

public import J2.ThreeEightyNine.TwoFit
public import J2.ThreeEightyNine.TwoBalance

/-! # Dividing the products at the first nonzero moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem quad_degree (c e : K) : (quad c e).Monic ∧ (quad c e).natDegree = 2 := by
  have ht : (C (2*c)*X).natDegree < ((X:K[X])^2).natDegree := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C,natDegree_X,natDegree_X_pow]
    decide
  have hd : (X^2-C (2*c)*X).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt ht]; simp
  have hv : (C e).natDegree < (X^2-C (2*c)*X).natDegree := by rw [natDegree_C,hd]; decide
  exact ⟨((monic_X_pow 2).sub_of_left (degree_lt_degree ht)).add_of_left
    (degree_lt_degree hv),(natDegree_add_eq_left_of_natDegree_lt hv).trans hd⟩

omit [CharZero K] [IsAlgClosed K] in
theorem linear_division (hf : F.Monic) (hm : M.Monic) (hp : 0 < M.natDegree)
    (hd : F.natDegree = M.natDegree+1) :
    ∃ (b : K) (D : K[X]), D.natDegree < M.natDegree ∧ F = M*(X-C b)+D := by
  have hn : M ≠ 1 := by intro he; simp [he] at hp
  have hl := natDegree_modByMonic_lt F hm hn
  have he : M*(F /ₘ M) = F - F %ₘ M := by
    rw [eq_sub_iff_add_eq,add_comm,modByMonic_add_div]
  have ht : (F /ₘ M).Monic := by
    have h := hf.sub_of_left (degree_lt_degree (show (F %ₘ M).natDegree < F.natDegree by omega))
    rw [← he,Monic,leadingCoeff_mul,hm.leadingCoeff,one_mul] at h
    exact h
  have ht' := ht.eq_X_add_C (by rw [natDegree_divByMonic _ hm,hd]; omega)
  refine ⟨-((F /ₘ M).coeff 0),_,hl,?_⟩
  rw [map_neg,sub_neg_eq_add,← ht',he,sub_add_cancel]

namespace Twin

theorem short (g : Twin P Q R T f J A n) (hh : H.natDegree < 3) (hz : row T 3 H = 0) :
    H.natDegree ≤ 1 := by
  have hs (j : ℕ) (hj : j < 2) : row T 3 (X^j) = 0 := by
    rw [row_pow]
    by_contra hn
    have := g.toThree.support (r:=0) hn
    omega
  have he := H.as_sum_range_C_mul_X_pow' hh
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one] at he
  rw [he,map_add,map_add,← smul_eq_C_mul,← smul_eq_C_mul,← smul_eq_C_mul,
    map_smul,map_smul,map_smul,hs 0 (by decide),hs 1 (by decide),smul_zero,smul_zero,
    zero_add,zero_add,row_pow,smul_eq_mul] at hz
  have ht := (mul_eq_zero.mp hz).resolve_right g.toThree.seed
  by_contra! hlt
  rw [← show H.natDegree = 2 by omega] at ht
  have hh' := leadingCoeff_eq_zero.mp (show H.leadingCoeff = 0 from ht)
  simp [hh'] at hlt

theorem divide (g : Twin P Q R T f J A 3) {W : K[X]} (hf : Mother f F L W u)
    (hs : Sides P A c e) (hm : Covers P M) (hM : M.Monic) (hd : M.natDegree = 2) :
    ∃ (w : K) (D : K[X]), D.natDegree ≤ 1 ∧ M*quad c e = F*(X-C w)+D := by
  obtain ⟨h₁,h₂⟩ := quad_degree c e
  obtain ⟨w,D,hl,he⟩ := linear_division (hM.mul h₁) hf.cubic (by rw [hf.three]; decide)
    (by rw [hM.natDegree_mul h₁,h₂,hd,hf.three])
  have ht := ((Jet.top hd.le).mul (outer_jet A c e)).base g (l:=725) (by decide)
  have hg : Covered M 2 (pack 2 M*outerQuad A c e) := Covered.pack_left hd.le _
  have hr := (outer_raised A c e).right (pack 2 M)
  rw [mul_comm] at hr
  have hz := g.vanish₃ hs hm (i:=2) ht (by decide) hg hr
  rw [he,map_add,g.row_base hf (dvd_mul_right _ _),zero_add] at hz
  rw [hf.three] at hl
  exact ⟨w,D,g.short hl hz,he⟩

end Twin

end J2.ThreeEightyNine.Eights
