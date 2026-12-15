module

public import J2.DoubleSeven.Below
public import J2.Approx.Lift

/-! # Products of polynomial probes following diagonal and finite centres -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {e e' : ℤ}

def probe (z : K) (p : K[X]) := J2.tilt (-z) (vertical p)

def liftAt (z : K) (j : ℕ) (G : Plane K) :=
  zoom 1 1 (center z (reindex (dir 1 1) j 1 G))

/-- A cost bound after following a diagonal centre z and its finite
centres given by p. The costs add when multiplying probes. -/
structure Test (z : K) (p : K[X]) (G : Plane K) (j : ℕ) (e : ℤ) : Prop where
  bound : Bound (dir 1 1) G j
  factor : ∃ s t : ℕ, (j:ℤ) ≤ e+s+t ∧ x K^s*vertical p^t ∣ liftAt z j G

omit [CharZero K] [IsAlgClosed K]
section

theorem Test.mono (h : Test z p P j e) (he : e ≤ e') : Test z p P j e' := by
  obtain ⟨s,t,hu,hd⟩ := h.factor
  exact ⟨h.bound,s,t,by omega,hd⟩

theorem free (h : Bound (dir 1 1) P j) : Test z p P j j :=
  ⟨h,0,0,by simp,by simp⟩

theorem Test.mul (h : Test z p P j e) (g : Test z p Q k e') :
    Test z p (P*Q) (j+k) (e+e') := by
  obtain ⟨s,t,hu,hd⟩ := h.factor
  obtain ⟨a,b,hv,hf⟩ := g.factor
  refine ⟨by rw [Nat.cast_add]; exact h.bound.mul g.bound,s+a,t+b,by omega,?_⟩
  rw [liftAt,Nat.cast_add,h.bound.reindex_mul g.bound,map_mul,map_mul,pow_add,pow_add,
    mul_mul_mul_comm]
  exact mul_dvd_mul hd hf

theorem Test.pow (h : Test z p P j e) (n : ℕ) : Test z p (P^n) (n*j) (n*e) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,pow_zero]
    exact free (by simpa using (bound_y K (dir 1 1)).pow 0)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem probe_bound (z : K) (hp : p.natDegree = j) :
    Bound (dir 1 1) (probe z p) j :=
  ((Approx.vertical_bound p).mono (by omega)).tilt (by decide) _

theorem lift_vertical (z : K) (hp : p.natDegree = j) :
    liftAt z j (probe z p) = x K^j*vertical p := by
  have hh : center z (reindex (dir 1 1) j 1 (probe z p)) =
      reindex (dir 1 1) j 1 (J2.tilt z (probe z p)) := by
    simpa only [center,J2.tilt,shiftY,pow_zero,mul_one] using
      ((probe_bound z hp).reverse_shift (m := 1) (n := 0) (by decide) z).symm
  rw [liftAt,hh,probe,J2.tilt_add,add_neg_cancel,J2.tilt_zero,(vertical p).as_sum,
    map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh' : entry (vertical p) (d 0) (d 1) ≠ 0 := by
    rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hd
  rw [← slice_coeff,slice_vertical,Polynomial.coeff_C] at hh'
  split at hh'
  · have := Polynomial.le_natDegree_of_ne_zero hh'
    rw [reindex_monomial,monomial_pair,monomial_pair,zoom,map_mul,map_mul,map_pow,map_pow,
      subst_x,subst_y,subst_C,idx_left,idx_right,wt_dir,mul_pow,pow_one]
    rw [show ((j:ℤ)-((d 0:ℤ)*1+d 1*1)).toNat = j-d 1 by omega,show d 0 = 0 by omega,pow_zero,
      ← mul_assoc (x K^(j-d 1)),← pow_add,Nat.sub_add_cancel (by omega),one_mul,mul_left_comm]
  · contradiction

theorem meet (z : K) (hp : p.natDegree = j) : Test z p (probe z p) j (-1) :=
  ⟨probe_bound z hp,j,1,by omega,by rw [lift_vertical z hp,pow_one]⟩

theorem approach (z : K) (hp : p.natDegree = j) : Test z q (probe z p) j 0 :=
  ⟨probe_bound z hp,j,0,by omega,by rw [lift_vertical z hp,pow_zero,mul_one]; exact dvd_mul_right _ _⟩

theorem zoom_order (hp : p ≠ 0) (hm : m ≤ p.rootMultiplicity z) (n : ℕ) :
    x K^(m*n) ∣ zoom 1 m (center z (vertical p^n)) := by
  obtain ⟨g,hg⟩ := (le_rootMultiplicity_iff hp).mp hm
  simp only [hg,center,zoom,map_mul,map_pow,map_sub,vertical_X,vertical_C,subst_y,subst_C,
    add_sub_cancel_right,pow_one]
  rw [mul_pow,← pow_mul,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end

end J2.DoubleSeven
