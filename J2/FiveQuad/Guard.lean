module

public import J2.DoubleTests.Chart

/-! # Multiplicative bounds for test weights at two reverse positions -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ}

def Deep (a : K) (l m : ℕ) (G : Plane K) : Prop :=
  x K^(5*m) ∣ zoom 5 l (center a G)

theorem Deep.add (h : Deep a l m P) (g : Deep a l m Q) : Deep a l m (P+Q) := by
  unfold Deep; rw [map_add,map_add]; exact dvd_add h g

theorem Deep.scale (h : Deep a l m P) (c : K) : Deep a l m (MvPolynomial.C c*P) := by
  unfold Deep; rw [map_mul,map_mul]; exact dvd_mul_of_dvd_right h _

theorem Deep.mul (h : Deep a l m P) (g : Deep a l n Q) : Deep a l (m+n) (P*Q) := by
  unfold Deep
  rw [map_mul,map_mul,mul_add,pow_add]
  exact mul_dvd_mul h g

theorem deep_x (a : K) (h : 5*m ≤ l*i) : Deep a l m (x K^i) := by
  unfold Deep center zoom
  rw [map_pow,subst_x,map_pow,subst_x,← pow_mul]
  exact pow_dvd_pow _ h

/-- m and n are the orders assigned to the two reverse positions. At a
common position the ramification is two and the orders add. -/
structure Guard (a b : K) (m n : ℕ) (G : Plane K) : Prop where
  level : Level (dir 1 3) G (m+n)
  grid : Grid G 2 5 ↑(13*(m+n):ℕ)
  left : Deep a 1 m (invert 3 (m+n) G)
  right : Deep b 1 n (invert 3 (m+n) G)
  both : a = b → Deep a 2 (m+n) (invert 3 (m+n) G)

theorem Guard.flip (h : Guard a b m n P) : Guard b a n m P := by
  constructor
  · rw [add_comm n]; exact h.level
  · rw [add_comm n]; exact h.grid
  · rw [add_comm n]; exact h.right
  · rw [add_comm n]; exact h.left
  intro he
  rw [add_comm n,he]
  exact h.both he.symm

theorem Guard.add (h : Guard a b m n P) (g : Guard a b m n Q) : Guard a b m n (P+Q) := by
  refine ⟨h.level.add g.level,?_,?_,?_,?_⟩
  · intro e he
    exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (h.grid e) (g.grid e)
  · unfold invert; rw [map_add]; exact h.left.add g.left
  · unfold invert; rw [map_add]; exact h.right.add g.right
  intro he
  unfold invert; rw [map_add]; exact (h.both he).add (g.both he)

theorem Guard.scale (h : Guard a b m n P) (c : K) : Guard a b m n (MvPolynomial.C c*P) := by
  have hg := (grid_C c 2 5).mul h.grid
  rw [zero_add] at hg
  refine ⟨h.level.C_mul _,hg,?_,?_,?_⟩
  · unfold invert; rw [reindex_C_mul]; exact h.left.scale c
  · unfold invert; rw [reindex_C_mul]; exact h.right.scale c
  intro he
  unfold invert; rw [reindex_C_mul]; exact (h.both he).scale c

theorem Guard.mul (h : Guard a b m n P) (g : Guard a b i j Q) :
    Guard a b (m+i) (n+j) (P*Q) := by
  have he : m+i+(n+j) = m+n+(i+j) := by omega
  have hv : invert 3 (m+i+(n+j)) (P*Q) = invert 3 (m+n) P*invert 3 (i+j) Q := by
    unfold invert
    rw [he,Nat.cast_add,add_mul]
    exact h.level.reindex_mul g.level 1
  constructor
  · unfold Level; rw [he,Nat.cast_add,add_mul]; exact h.level.mul g.level
  · rw [he,mul_add,Nat.cast_add]; exact h.grid.mul g.grid
  · rw [hv]; exact h.left.mul g.left
  · rw [hv]; exact h.right.mul g.right
  intro h₀
  rw [hv,he]; exact (h.both h₀).mul (g.both h₀)

theorem guard_x_power (a b : K) (hi : i+j = 3*(m+n))
    (hg : (5:ℤ) ∣ (i:ℤ)-↑(13*(m+n):ℕ)) (hm : 5*m ≤ j) (hn : 5*n ≤ j) :
    Guard a b m n (x K^i) := by
  have hv : invert 3 (m+n) (x K^i) = x K^j := by
    unfold invert
    rw [show x K^i = MvPolynomial.monomial (idx i 0) 1 by simp [monomial_pair],reindex_term]
    simp only [wt_idx,dir_zero,dir_one,idx_right]
    rw [show (↑(m+n:ℕ)*(↑(3:ℕ):ℤ)-(↑i*1+↑(0:ℕ)*↑(3:ℕ))).toNat = j by omega]
    simp
  constructor
  · apply ((bound_x K _).pow i).mono
    simp; omega
  · intro e he
    have h₀ := (grid_x K 2 5).pow i e he
    rw [mul_one] at h₀
    convert dvd_add h₀ hg using 1
    ring
  · rw [hv]; exact deep_x a (by omega)
  · rw [hv]; exact deep_x b (by omega)
  intro _
  rw [hv]; exact deep_x a (by omega)

def line (a : K) := y K-MvPolynomial.C a*x K^3

theorem guard_line (a b : K) : Guard a b 1 0 (line a) := by
  have hv : invert 3 1 (line a) = y K-MvPolynomial.C a := by
    have hy : reindex (dir 1 3) 3 1 (y K) = y K := by
      rw [show y K = MvPolynomial.monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
      norm_num [wt_pair,monomial_pair]
    have hx : reindex (dir 1 3) 3 1 (x K^3) = 1 := by
      rw [show x K^3 = MvPolynomial.monomial (idx 3 0) 1 by simp [monomial_pair],reindex_term]
      norm_num [wt_pair]
    norm_num [line,invert,reindex_C_mul,hy,hx]
  have h₀ (l : ℕ) : Deep a l 1 (y K-MvPolynomial.C a) := by
    simp [Deep,zoom,center]
  constructor
  · simpa [line,Level] using (bound_y K (dir 1 3)).sub
      (show Bound (dir 1 3) (MvPolynomial.C a*x K^3) 3 by
        simpa using ((bound_x K (dir 1 3)).pow 3).C_mul a)
  · intro e he
    rw [line,sub_eq_add_neg,← neg_mul,← map_neg] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with he|he
    · rw [y,MvPolynomial.support_X,Finset.mem_singleton] at he
      subst e; norm_num
    have h := ((grid_C (-a) 2 5).mul ((grid_x K 2 5).pow 3)) e he
    norm_num at h ⊢
    omega
  · rw [add_zero,hv]; exact h₀ _
  · simp [Deep]
  intro _
  rw [add_zero,hv]; exact h₀ _

theorem guard_x (a b : K) : Guard a b 1 1 (x K) := by
  simpa using guard_x_power (i := 1) (m := 1) (n := 1) (j := 5) a b
    rfl (by decide) (by decide) (by decide)

theorem guard_one (a b : K) : Guard a b 2 3 1 := by
  simpa using guard_x_power (i := 0) (m := 2) (n := 3) (j := 15) a b
    rfl (by decide) (by decide) (by decide)

end J2.FiveQuad
