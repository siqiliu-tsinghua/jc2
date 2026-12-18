module

public import J2.Split360.Nine.Anchor

/-! # The polynomial part of a root taken at horizontal infinity -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem pad_iff : x K^n ∣ P-Q ↔ ∀ i : ℕ, i < n → coeffX P i=coeffX Q i := by
  refine ⟨fun h _ hi => coeffX_eq h hi,?_⟩
  intro h
  apply x_pow_dvd
  intro d hd
  by_contra! hi
  have ht := congrArg (fun f : K[X] => f.coeff (d 1)) (h (d 0) hi)
  rw [coeffX_coeff,coeffX_coeff,entry,entry,idx_eta] at ht
  exact MvPolynomial.mem_support_iff.mp hd (by rw [MvPolynomial.coeff_sub,ht,sub_self])

theorem polynomial_part (hp : MonicY P n) (m d : ℕ) :
    ∃ R : Plane K, MonicY R d ∧
      ∀ j : ℕ, j ≤ d → slice R j=term m n P (d-j) := by
  let R := ∑ j ∈ Finset.range (d+1), along (term m n P (d-j))*y K^j
  have he (i : ℕ) : slice R i=if i < d+1 then term m n P (d-i) else 0 := by
    unfold R
    have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
        slice (∑ j ∈ s, f j) i = ∑ j ∈ s, slice (f j) i := by
      simp only [slice,stripe,map_sum]
    rw [hs]
    simp only [slice_along_term,Finset.sum_ite_eq',Finset.mem_range]
  refine ⟨R,⟨horizontal_bound fun i hi => ?_,?_⟩,fun i hi => ?_⟩
  · rw [he,ite_eq_right (by omega)]
  · rw [he,ite_eq_left (by omega),Nat.sub_self,term_zero hp]
  rw [he,ite_eq_left (by omega)]

structure Approx (m n d : ℕ) (P R : Plane K) : Prop where
  positive : 0<m
  size : m*d=n
  short : d+1<18
  range : d+1 ≤ n
  source : MonicY P n
  target : MonicY R d
  rem : Bound (axis 1) (P-R^m) ↑(n-(d+1):ℕ)

theorem pow_pad (h : x K^N ∣ P-Q) (m : ℕ) : x K^N ∣ P^m-Q^m := by
  rw [← geom_sum₂_mul]
  exact dvd_mul_of_dvd_right h _

theorem approximate [CharZero K] {d : ℕ} (hp : MonicY P n) (hm : 0<m)
    (hs : m*d=n) (hd : d+1<18) (hn : d+1 ≤ n) :
    ∃ R, Approx m n d P R ∧ ∀ j : ℕ, j ≤ d → slice R j=term m n P (d-j) := by
  obtain ⟨R,hr,he⟩ := polynomial_part hp m d
  have hx : x K^(d+1) ∣ root m (topY n P) 18-topY d R := by
    apply pad_iff.mpr
    intro i hi
    rw [topRow hr.bound (by omega : i+(d-i)=d),he _ (by omega),Nat.sub_sub_self (by omega : i ≤ d)]
    rfl
  have hb : x K^(d+1) ∣ topY n P-topY d R^m := by
    simpa only [sub_add_sub_cancel] using dvd_add
      ((pow_dvd_pow _ hd.le).trans (root_pow hm (top_border hp) 18)) (pow_pad hx m)
  rw [← top_pow hr.bound,hs] at hb
  have hr' := (hr.pow m).bound
  rw [hs] at hr'
  refine ⟨R,⟨hm,hs,hd,hn,hp,hr,horizontal_bound ?_⟩,he⟩
  intro j hj
  rcases le_or_gt j n with h|h
  · have hh := coeffX_eq hb (by omega : n-j < d+1)
    rw [topRow hp.bound (by omega : n-j+j=n),topRow hr' (by omega : n-j+j=n)] at hh
    rw [slice_sub,hh,sub_self]
  exact (hp.bound.sub hr').slice_zero (by omega)

theorem Approx.move (h : Approx m n k P R) (p : K[X]) :
    Approx m n k (translateY p P) (translateY p R) := by
  refine ⟨h.positive,h.size,h.short,h.range,move_monic h.source p,move_monic h.target p,?_⟩
  rw [← map_pow,← map_sub]
  exact h.rem.translateY p

end J2.Split360.Nine
