module

public import J2.TwinTwelve.Seven
public import J2.Sixfold.Rows

/-! # Reading the two endpoints of the later Newton faces -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open MvPolynomial Residue Cover OneForty TwoRoots Sixfold Sixfold.Last Cluster

variable {K : Type*} [Field K] {P Q H F G S U V L : Plane K} {a b c d u t r z J : K}
    {f : Polynomial K} {m n e k i j R : ℕ}

theorem bend_face {p q M : ℤ}
    (hp : p ≤ 0) (hq : 0 < q) (h : Bound (dir p q) (reverse₃ m P) M) :
    face (dir p q) M (bend t c d m P) = face (dir p q) M (reverse₃ m P) := by
  let w := dir p q
  have hh : face w (w 1) (adjust₃ t c d) = y K := by
    have hx := bound_x K (dir p q)
    rw [adjust₃,map_add,map_add,map_sub]
    unfold w
    rw [((hx.pow 3).C_mul _).face_zero (by rw [dir_zero,dir_one]; omega),
      ((hx.pow 2).C_mul _).face_zero (by rw [dir_zero,dir_one]; omega),
      (hx.C_mul _).face_zero (by rw [dir_zero,dir_one]; omega),sub_zero,add_zero,add_zero,
      (isWeightedHomogeneous_X K (dir p q) 1).weightedHomogeneousComponent_same]
  rw [bend,h.face_subst (bound_x _ _) (adjust_bound hp (by omega)),hh,
    (isWeightedHomogeneous_X K (dir p q) 0).weightedHomogeneousComponent_same,subst_id]

theorem Regular.corner {A p M : ℤ} (h : Regular m t c d P)
    (hr : Bound (dir A (-p)) P M) (hp : 0 ≤ p) (ha : 3*p < A)
    (he : wt (dir A (-p)) (idx k j) = M) (hi : i+j = 3*k) :
    entry (readBack t c d m P) i k = entry P k j := by
  by_cases hk : k ≤ m
  swap
  · rw [← slice_coeff,h.degree.slice_zero (by omega),
      ← coeffX_coeff,h.cap.coeffX_zero (by omega)]
    simp
  let l := 3*m+j-3*k
  have hl : l+3*k = 3*m+j := by unfold l; omega
  rw [readBack,h.bound.reindex_entry (i := l) (by omega),← reverse_entry h.cap hl]
  have hh := congrArg (fun R : Plane K => R.coeff (idx l k))
    (bend_face (t := t) (c := c) (d := d) (by omega) (by omega)
      (Regular.reverse_side h.cap hr))
  have hw : wt (dir (-p) (A-3*p)) (idx l k) = M-3*m*p := by
    rw [wt_dir,idx_left,idx_right] at he ⊢
    have hv : (l:ℤ)+3*k = 3*m+j := by exact_mod_cast hl
    linear_combination he - p*hv
  simpa only [coeff_face,hw,ite_true,entry] using hh

inductive LateOrbit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | seven : LateOrbit 15 7 1 4 3 5 16 20
  | eleven : LateOrbit 25 11 3 2 1 1 8 30

variable {A p q l D E : ℕ} {w : ℤ}

theorem LateOrbit.terminal [CharZero K] [IsAlgClosed K]
    (o : LateOrbit A n p q l k D E) (h : Chart P Q 2 3 D E k) (hg : Grid P A n w) :
    Tie P Q 2 3 k 5 2 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by cases o <;> decide +kernel)
    (by decide : Nat.Coprime 5 2) (by cases o <;> decide)
  cases path with
  | refl => exact t
  | @push R S H m z path t₀ _ H' hz =>
    have hl := H'.after t₀ hz t
    have hs : Starts R (2*k) := by
      have ht := h.first
      exact ⟨by rw [path.border_eq.1]; exact ht.1,by rw [path.border_eq.1]; exact ht.2⟩
    have hh := (path.grid h hg).pure H' hz h.rp h.kp hs.mem
    have : m = 1 ∨ m = 2 := by have := t₀.ap; omega
    rcases this with rfl|rfl <;> cases o <;> exact absurd hh (by decide)

structure TableEnd (p q l e : ℕ) (P : Plane K) : Prop where
  monic : MonicY P (4*e)
  right : Bound (dir 1 (-1)) P e
  upper : Bound (dir p q) P (↑(q*(4*e):ℕ))
  corner : entry P (q*e) (l*e) ≠ 0

theorem make_monic (hh : Bound (axis 1) P m) (h : Bound (dir p q) P (↑(q*m:ℕ)))
    (hp : 0 < p) (hn : entry P 0 m ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ MonicY (C z*P) m := by
  have he : slice P m = Polynomial.C (entry P 0 m) := by
    ext i
    rw [slice_coeff,Polynomial.coeff_C]
    split
    · next hi => rw [hi]
    next hi =>
      by_contra he
      have hw := h _ (mem_support_iff.mpr he)
      rw [wt_dir,idx_left,idx_right] at hw
      have ht := Nat.mul_pos (Nat.pos_of_ne_zero hi) hp
      rw [Nat.cast_mul,mul_comm (q:ℤ)] at hw
      have : (0:ℤ) < i*p := by exact_mod_cast ht
      omega
  refine ⟨_,inv_ne_zero hn,hh.C_mul _,?_⟩
  rw [slice_scale,he,← map_mul,inv_mul_cancel₀ hn,map_one]

end J2.TwinTwelve
