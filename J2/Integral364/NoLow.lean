module

public import J2.Integral364.Vanish
public import J2.Integral364.Join

/-! # Every good reduction retains a nonzero first residue -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharP K 19] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

omit [CharP K 19] in
theorem shift19 (h : eqn (cube a b c) (tail a b c k l m n r) (small k l m) = C J)
    (hj : J ≠ 0) (hc : (upperRows (cube a b c) (tail a b c k l m n r)
      (small k l m)).natDegree ≤ 7) (t : K) :
    Lines (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) k (l+k*t)
      m (n+2*m*t) (r+n*t+m*t^2) ∧
    (upperRows (cube (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3)) (tail (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) k (l+k*t)
      m (n+2*m*t) (r+n*t+m*t^2)) (small k (l+k*t) m)).natDegree ≤ 7 := by
  let σ := taylorAlgHom t
  have hd (A : K[X]) : σ (derivative A) = derivative (σ A) := by
    change taylor t (derivative A) = derivative (taylor t A)
    simp [taylor_apply,derivative_comp]
  have hσ (v : K) : σ (C v) = C v := by simp [σ]
  have hx : σ X = X+C t := by change taylor t X = _; simp
  have he := congrArg σ h
  simp only [eqn,map_sub,map_add,map_mul,map_pow,map_ofNat,hd,hσ] at he
  have hT : σ (cube a b c) = cube (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) := by
    simp only [cube,map_add,map_mul,map_pow,hσ,hx,map_ofNat]
    ring
  have hL : σ (tail a b c k l m n r) =
      tail (a+3*t) (b+2*a*t+3*t^2) (c+b*t+a*t^2+t^3) k (l+k*t)
        m (n+2*m*t) (r+n*t+m*t^2) := by
    simp only [tail,quad,map_add,map_mul,map_pow,hσ,hx,hT,map_ofNat]
    ring
  have hM : σ (small k l m) = small k (l+k*t) m := by
    simp only [small,quad,map_add,map_mul,map_pow,hσ,hx,map_ofNat]
    ring
  rw [hT,hL,hM] at he
  refine ⟨extract he hj,?_⟩
  have h0 : (σ (upperRows (cube a b c) (tail a b c k l m n r) (small k l m))).natDegree ≤ 7 :=
    (natDegree_taylor _ _).trans_le hc
  simp only [upperRows,map_add,map_sub,map_mul,map_pow,map_ofNat,hT,hL,hM] at h0
  exact h0

theorem special_impossible (h : Lines a b c k 0 m n r)
    (hc : (upperRows (cube a b c) (tail a b c k 0 m n r) (small k 0 m)).natDegree ≤ 7) :
    False := by
  obtain ⟨d,t,hd,ht,hb,hc',hk,hm,hn,hr⟩ := h.special
  subst r n m k c b
  rw [Energy.identity] at hc
  exact Energy.vanish hd ht hc

theorem not_low (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hma : A.Monic) (hmb : B.Monic) (hw : W.natDegree ≤ 7) (he : B = T*A+W)
    (hp : (A^4-B^3).natDegree ≤ 16) (hj : J ≠ 0)
    (h : 3*A*derivative B-4*derivative A*B = C J) : False := by
  obtain ⟨hd,ht,hl⟩ := low_tail ha hb hma hmb hw he hp
  have hh := expand_cube ht hd
  generalize T.coeff 2 = a, T.coeff 1 = b, T.coeff 0 = c at hh
  subst T
  obtain ⟨k,l,m,n,r,hL⟩ := expand_tail hl a b c
  let T := cube a b c
  let L := tail a b c k l m n r
  let M := small k l m
  replace hl : L.natDegree ≤ 4 := by rw [hL] at hl; exact hl
  have hm : M.natDegree ≤ 2 := by unfold M small quad; compute_degree
  have he' : A = T^3+L := by rw [← show A-T^3 = L from hL]; ring
  rw [he'] at hp h
  have hB : joined T L M = 9*B := unique_join hb hmb hd ht hl hm (candidate ..) hp
  have hu := short_rows hd hl hm (M := M) (by
    rw [hB,show 729*(T^3+L)^4-(9*B)^3 = 729*((T^3+L)^4-B^3) by ring,← map_ofNat C]
    exact (natDegree_C_mul_le ..).trans hp)
  have heq : eqn T L M = C (9*J) := by
    rw [eqn,show M = 9*B-9*T^4-12*T*L by unfold joined at hB; linear_combination hB]
    norm_num [derivative_mul,derivative_add,derivative_sub,derivative_pow,map_mul,map_ofNat] at h ⊢
    linear_combination 9*h
  have hj' : 9*J ≠ 0 := mul_ne_zero (unit19 9 (by decide)) hj
  have hk := (extract heq hj').nonzero19
  have hv := shift19 heq hj' hu (-l/k)
  rw [mul_div_cancel₀ _ hk,add_neg_cancel] at hv
  exact special_impossible hv.1 hv.2

end J2.Integral364
