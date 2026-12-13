module

public import J2.Local.Change

/-! # The initial exponent at X = 0 -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {a : ℤ}
  {i : Fin 2} {k l : ℕ} {m : Exponent}

def border : Plane K →ₐ[K] Polynomial K :=
  aeval fun j : Fin 2 => if j = 0 then 0 else Polynomial.X

@[simp] theorem border_x : border (x K) = 0 := by simp [border,x]
@[simp] theorem border_y : border (y K) = Polynomial.X := by simp [border,y]
@[simp] theorem border_C (c : K) : border (C c : Plane K) = Polynomial.C c := aeval_C _ _

theorem border_coeff (P : Plane K) (k : ℕ) :
    (border P).coeff k = P.coeff (idx 0 k) := by
  conv_lhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_monomial,monomial_pair,map_mul,map_mul,map_pow,map_pow,border_C,border_x,border_y]
  by_cases hx : m 0 = 0
  · have h : m = idx 0 k ↔ k = m 1 := by
      constructor
      · rintro rfl; simp
      · intro he
        exact exp_ext (by simp [hx]) (by simp [he])
    rw [hx,pow_zero,one_mul,Polynomial.coeff_C_mul_X_pow]
    simp only [h]
  · have hne : m ≠ idx 0 k := fun he => hx (by rw [he,idx_left])
    simp [hx,hne]

theorem border_subst (P Q : Plane K) :
    border (subst (x K) Q P) = (border P).comp (border Q) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,Polynomial.add_comp]
  | mul_X p j ih =>
    rw [map_mul,map_mul,map_mul,ih,Polynomial.mul_comp]
    have hi : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl|rfl
    · change _ * border (subst _ _ (x K)) = _ * (border (x K)).comp _
      simp
    · change _ * border (subst _ _ (y K)) = _ * (border (y K)).comp _
      simp

theorem Bound.border_reindex (h : Bound w P a) (i : Fin 2) :
    border (reindex w a i P) = profile i (face w a P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh : IsWeightedHomogeneous w (monomial m (P.coeff m)) (wt w m) :=
    isWeightedHomogeneous_monomial w m _ rfl
  rw [reindex_term,map_mul,map_mul,map_pow,map_pow,border_C,border_x,border_y]
  rcases (h m hm).eq_or_lt with he|hlt
  · rw [← he,hh.weightedHomogeneousComponent_same,profile_monomial,sub_self,
      Int.toNat_zero,pow_zero,one_mul]
  · rw [(bound_of_homogeneous hh).face_zero hlt,zero_pow (by omega :
        (a - wt w m).toNat ≠ 0),zero_mul,mul_zero,map_zero]

structure Starts (P : Plane K) (k : ℕ) : Prop where
  ne : border P ≠ 0
  ord : (border P).natTrailingDegree = k

theorem Starts.mem (h : Starts P k) : idx 0 k ∈ P.support := by
  rw [mem_support_iff,← border_coeff,← h.ord,Polynomial.coeff_natTrailingDegree_ne_zero]
  exact h.ne

theorem Starts.nonzero (h : Starts P k) : P ≠ 0 :=
  support_nonempty.mp ⟨_,h.mem⟩

theorem Starts.le (h : Starts P k) (hm : m ∈ P.support) (hx : m 0 = 0) :
    k ≤ m 1 := by
  rw [← h.ord]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [border_coeff,← hx,idx_eta]
  exact mem_support_iff.mp hm

theorem Starts.mul (h : Starts P k) (g : Starts Q l) : Starts (P * Q) (k+l) :=
  ⟨by rw [map_mul]; exact mul_ne_zero h.ne g.ne,
    by rw [map_mul,Polynomial.natTrailingDegree_mul h.ne g.ne,h.ord,g.ord]⟩

theorem Starts.shift (h : Starts P k) (he : border Q = Polynomial.X) :
    Starts (subst (x K) Q P) k :=
  ⟨by rw [border_subst,he,Polynomial.comp_X]; exact h.ne,
    by rw [border_subst,he,Polynomial.comp_X]; exact h.ord⟩

theorem trailing_pow (f : Polynomial K) (hf : f ≠ 0) (n : ℕ) :
    (f^n).natTrailingDegree = n*f.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Polynomial.natTrailingDegree_mul (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]

theorem starts_reindex (h : Bound w P a) {H : Plane K} {c z : K}
    {r : ℕ} (hc : c ≠ 0) (he : face w a P = C c * H^r)
    (hn : profile i H ≠ 0) (hz : (profile i H).rootMultiplicity z = k) :
    Starts (subst (x K) (y K+C z) (reindex w a i P)) (r*k) := by
  have hh : border (subst (x K) (y K+C z) (reindex w a i P)) =
      Polynomial.C c * ((profile i H).comp (Polynomial.X+Polynomial.C z))^r := by
    have hC : profile i (C c : Plane K) = Polynomial.C c := aeval_C _ _
    rw [border_subst,h.border_reindex,he,map_mul,map_pow,hC,map_add,border_y,border_C,
      Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp]
  have hn' : (profile i H).comp (Polynomial.X+Polynomial.C z) ≠ 0 :=
    mt Polynomial.comp_X_add_C_eq_zero_iff.mp hn
  have hc' := (Polynomial.C_ne_zero.mpr hc)
  refine ⟨by rw [hh]; exact mul_ne_zero hc' (pow_ne_zero _ hn'),?_⟩
  rw [hh,Polynomial.natTrailingDegree_mul hc' (pow_ne_zero _ hn'),
    Polynomial.natTrailingDegree_C,zero_add,trailing_pow _ hn',
    ← Polynomial.rootMultiplicity_eq_natTrailingDegree,hz]

end J2
