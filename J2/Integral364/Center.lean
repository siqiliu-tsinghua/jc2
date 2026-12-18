module

public import J2.Integral364.Solve
public import J2.GD.Positive.Normalize

/-! # Translation and exclusion of a vanishing first residue -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

omit [CharZero K] in
theorem shift (h : eqn (cube a b c) (tail a b c k l m n r) (small k l m) = C J)
    (hj : J ≠ 0) (t : K) :
    Lines (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) k (l+k*t)
      m (n+2*m*t) (r+n*t+m*t^2) := by
  let σ := taylorAlgHom t
  have hd (A : K[X]) : σ (derivative A) = derivative (σ A) := by
    change taylor t (derivative A) = derivative (taylor t A)
    simp [taylor_apply,derivative_comp]
  have hc (v : K) : σ (C v) = C v := by simp [σ]
  have hx : σ X = X+C t := by change taylor t X = _; simp
  have he := congrArg σ h
  simp only [eqn,map_sub,map_add,map_mul,map_pow,map_ofNat,hd,hc] at he
  have hT : σ (cube a b c) = cube (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) := by
    simp only [cube,map_add,map_mul,map_pow,hc,hx,map_ofNat]
    ring
  have hL : σ (tail a b c k l m n r) =
      tail (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) k (l+k*t)
        m (n+2*m*t) (r+n*t+m*t^2) := by
    simp only [tail,quad,map_add,map_mul,map_pow,hc,hx,hT,map_ofNat]
    ring
  have hM : σ (small k l m) = small k (l+k*t) m := by
    simp only [small,quad,map_add,map_mul,map_pow,hc,hx,map_ofNat]
    ring
  rw [hT,hL,hM] at he
  exact extract he hj

theorem low_impossible (ht : T.Monic) (hd : T.natDegree = 3)
    (ha : (T^3+L).natDegree = 9) (hl : L.natDegree ≤ 4) (hm : M.natDegree ≤ 2)
    (h : eqn T L M = C J) (hj : J ≠ 0) : False := by
  have he := expand_cube ht hd
  generalize T.coeff 2 = a, T.coeff 1 = b, T.coeff 0 = c at he
  subst T
  obtain ⟨k,l,m,n,r,rfl⟩ := expand_tail hl a b c
  rw [small_shape h ha hm] at h
  have hk := (extract h hj).nonzero
  have hh := shift h hj (-l/k)
  rw [mul_div_cancel₀ _ hk,add_neg_cancel] at hh
  exact impossible hh

theorem no_remainder (h : 3*A*derivative B-4*derivative A*B = C J)
    (ha : A.natDegree = 9) (hb : B.natDegree = 12) (hm : A.Monic) (hn : B.Monic)
    (hj : J ≠ 0) (hw : W.natDegree ≤ 7) (he : B = T*A+W) : False := by
  obtain ⟨hd,hl⟩ := term_bound h ha hb hw he
  have ht : T.Monic := by
    have hu : (T*A).Monic := by
      rw [show T*A = B-W by rw [he,add_sub_cancel_right],Monic,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega : W.natDegree < B.natDegree))]
      exact hn
    rw [Monic,leadingCoeff_mul,hm.leadingCoeff,mul_one] at hu
    exact hu
  have hh := cubic_bound hm ht ha hd hl
  set L := A-T^3
  have he' : A = T^3+L := by unfold L; ring
  rw [he'] at h ha
  obtain ⟨M,hM,h'⟩ := second_bound h hd hh ha hb hn ht
  exact low_impossible ht hd ha hh hM h' (by simp [hj])

end J2.Integral364
