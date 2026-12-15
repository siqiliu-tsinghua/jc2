module

public import J2.FivePair.Test
public import J2.GD.Count

/-! # A single multiplier interpolating the three next centers -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

def factor (a : K) := y K-C a*x K

def tri (i : ℕ) (a b c u v w : K) : Plane K :=
  y K^i * (factor a * factor b * factor c - C u*(factor b * factor c) -
    C v*(factor c * factor a) - C w*(factor a * factor b))

def revTri (i : ℕ) (a b c u v w : K) : Plane K :=
  y K^i * ((y K-C a)*(y K-C b)*(y K-C c) - C u*x K*((y K-C b)*(y K-C c)) -
    C v*x K*((y K-C c)*(y K-C a)) - C w*x K*((y K-C a)*(y K-C b)))

theorem bound_tri (i : ℕ) (a b c u v w : K) : Level (dir 1 1) (tri i a b c u v w) (i+3) := by
  have hy := bound_y K (dir 1 1)
  have ht (z : K) : Bound (dir 1 1) (factor z) 1 := hy.sub ((bound_x K _).C_mul z)
  have hc (z : K) : Bound (dir 1 1) (C z) 1 := (bound_C _ _).mono (by decide)
  have hh := ((((ht a).mul (ht b)).mul (ht c)).sub
    ((hc u).mul ((ht b).mul (ht c)))).sub ((hc v).mul ((ht c).mul (ht a)))
  exact ((hy.pow i).mul (hh.sub ((hc w).mul ((ht a).mul (ht b))))).mono (by
    rw [dir_one]; omega)

theorem reflect_tri (i : ℕ) (a b c u v w : K) :
    invert 1 (i+3) (tri i a b c u v w) = revTri i a b c u v w := by
  have hy := bound_y K (dir 1 1)
  have ht (z : K) : Bound (dir 1 1) (factor z) 1 := hy.sub ((bound_x K _).C_mul z)
  have hc (z : K) : Bound (dir 1 1) (C z) 1 := (bound_C _ _).mono (by decide)
  have hh := (((((ht a).mul (ht b)).mul (ht c)).sub
    ((hc u).mul ((ht b).mul (ht c)))).sub ((hc v).mul ((ht c).mul (ht a)))).sub
      ((hc w).mul ((ht a).mul (ht b)))
  have hr (z : K) : reindex (dir 1 1) 1 1 (factor z) = y K-C z := by
    rw [factor,map_sub,reindex_C_mul,show reindex (dir 1 1) 1 1 (x K) = 1 from reindex_x K (dir 1 1)]
    simpa using congrArg (· - C z) (reindex_ypow K (dir 1 1) 1)
  unfold invert tri revTri
  rw [Nat.cast_one,Nat.cast_add,mul_one,
    show (i:ℤ)+↑(3:ℕ) = i*dir 1 1 1 + (1+1+1) by rw [dir_one]; omega,
    (hy.pow i).reindex_mul hh,reindex_ypow,map_sub,map_sub,map_sub,
    ((ht a).mul (ht b)).reindex_mul (ht c),(ht a).reindex_mul (ht b),
    show (1:ℤ)+1+1 = 1+(1+1) by decide,(hc u).reindex_mul ((ht b).mul (ht c)),(ht b).reindex_mul (ht c),
    (hc v).reindex_mul ((ht c).mul (ht a)),(ht c).reindex_mul (ht a),
    (hc w).reindex_mul ((ht a).mul (ht b)),(ht a).reindex_mul (ht b)]
  simp [hr,reindex_C]

theorem cycle (i : ℕ) (a b c u v w : K) :
    revTri i a b c u v w = revTri i b c a v w u := by
  unfold revTri
  ring

theorem align_tri {w : K} (i : ℕ) (b c v : K)
    (hp : Bound (inward 1 1) (center a P) (-(E:ℤ)))
    (ha : ∀ z : K, (initialCol (center a P) 1 1 E).natDegree = E → 0 < E →
      (initialCol (center a P) 1 1 E).rootMultiplicity z = E → z = u) :
    Aligned P (revTri i a b c u v w) a i E E := by
  let A := x K*y K+C a
  let W := A^i * ((y K-C u)*(A-C b)*(A-C c) - C v*x K*((A-C c)*y K) -
    C w*x K*(y K*(A-C b)))
  refine .small (W := W) hp ?_ ?_
  · simp only [W,A,revTri,zoom,center,map_sub,map_mul,map_add,map_pow,subst_y,subst_C,
      subst_x,pow_one,add_sub_cancel_right]
    ring
  · intro z hd hk hz
    rw [ha z hd hk hz]
    simp [W]

variable [CharZero K] [IsAlgClosed K] {q : ℕ} {u₀ : ℤ}

theorem three_test (h : Table P Q R m n 1) (hs : Source P Q E F u₀) (hh : 1 ≤ u₀)
    (hc : u₀ ≤ E+(F:ℤ)) (he : 0 < E) (hm : m = 3*E) (hn : n = 3*F)
    (hq : E+q = F) (hi : i ≤ 1)
    (hp : ∀ z : K, 0 < (faceCol (dir 1 1) m P).rootMultiplicity z →
      (faceCol (dir 1 1) m P).rootMultiplicity z = E ∧
      Bound (inward 1 1) (center z (invert 1 m P)) (-(E:ℤ))) (N : ℕ) :
    Test P Q m N (q+2) (i+3) := by
  classical
  let f := faceCol (dir 1 1) m P
  have hv : idx 0 m ∈ P.support := mem_support_iff.mpr
    (by rw [← border_coeff,h.monic.border_top]; exact one_ne_zero)
  have hd : f.natDegree = m := by
    simpa [f] using (show Level (dir 1 1) P m from h.first).faceCol_degree hv
      (by decide) (by decide)
  have hf : f ≠ 0 := fun hz => by rw [hz,Polynomial.natDegree_zero] at hd; omega
  have hcard : f.roots.toFinset.card = 3 := by
    have hu : f.roots.toFinset.card * E = 3*E := by
      rw [← hm,← hd,← GD.degree_sum,← smul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro z hz
      exact (hp z ((GD.root_mem hf).mp hz)).1.symm
    exact Nat.eq_of_mul_eq_mul_right he hu
  obtain ⟨a,b,c,_,_,_,hr⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨u,hu⟩ := align_root (initialCol (center a (invert 1 m P)) 1 1 E) E
  obtain ⟨v,hv⟩ := align_root (initialCol (center b (invert 1 m P)) 1 1 E) E
  obtain ⟨w,hw⟩ := align_root (initialCol (center c (invert 1 m P)) 1 1 E) E
  apply test h hs hh hc he hm hn hq hi (bound_tri i a b c u v w) (c := u+v+w) _
    (reflect_tri i a b c u v w) _ N
  · simp [tri,factor,pow_add]
    ring
  intro z k hk ho
  have hz : 0 < f.rootMultiplicity z := ho.symm ▸ hk
  obtain ⟨ho',hb⟩ := hp z hz
  obtain rfl : k = E := ho.symm.trans ho'
  rw [← GD.root_mem hf,hr] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact align_tri _ _ _ _ hb hu
  · rw [cycle]
    exact align_tri _ _ _ _ hb hv
  · rw [cycle,cycle]
    exact align_tri _ _ _ _ hb hw

end J2.FivePair
