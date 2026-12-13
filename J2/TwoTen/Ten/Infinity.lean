module

public import J2.TwoTen.Ten.Boundary

/-! # Two inequalities at infinity in the last table -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P U V : Plane K} {s r E i j k : ℕ} {δ z c a m : K}

theorem cross_mul {u v : ℤ} (h : Bound (axis 1) U u) (g : Bound (axis 1) V v) :
    cross (u+v) (U*V) = cross u U * cross v V := h.reindex_mul g 0

theorem cross_pow {u : ℤ} (h : Bound (axis 1) U u) (k : ℕ) :
    cross (k*u) (U^k) = cross u U ^ k := h.reindex_pow 0 k

theorem cross_term (h : Bound (axis 1) U 1) (g : Bound (axis 1) V 1)
    (l : ℤ) (he : (i:ℤ)+j ≤ l) (k : ℕ) :
    cross l (x K^k*(U^i*V^j)) = x K^(l-i-j).toNat *
      (y K^k*(cross 1 U^i*cross 1 V^j)) := by
  have ht := ((x_bound K).pow k).mul ((h.pow i).mul (g.pow j))
  have hb : (k:ℤ)*0+(i*1+j*1) ≤ l := by omega
  rw [cross,ht.reindex_raise hb,
    ((x_bound K).pow _).reindex_mul ((h.pow _).mul (g.pow _)),
    (h.pow _).reindex_mul (g.pow _),(x_bound K).reindex_pow,h.reindex_pow,g.reindex_pow,
    show reindex (axis 1) 0 0 (x K) = _ from cross_x,
    show l-(k*0+(i*1+j*1)) = l-i-j by omega]
  rfl

theorem slant_term (δ c a m t : K) (h : i+j ≤ E+r) (h' : i ≤ E+j) (k : ℕ) :
    Bound (inward 2 1) (slant δ (cross (E+r:ℤ)
      (C t * (x K^k*(near c a m^i*branch δ (near c a m)^j))))) (-↑r) := by
  have hu := near_bound c a m
  have he (R : Plane K) : cross (E+r:ℤ) (C t * R) = C t*cross (E+r:ℤ) R := reindex_C_mul ..
  rw [he,cross_term hu (branch_bound δ hu) _ (by omega),map_mul,map_mul,map_mul,map_mul,
    map_pow,map_pow,map_pow,map_pow,show slant δ (C t) = C t from subst_C ..,
    show slant δ (x K) = x K from subst_x ..]
  apply Bound.C_mul
  apply (((bound_x K _).pow _).mul (((nonpos _ 2 1).pow _).mul
    (((nonpos _ 2 1).pow _).mul ((slant_branch δ c a m).pow _)))).mono
  norm_num [inward]
  omega

theorem Box.slant_bound (h : Box P E r δ)
    (hl : LowSide E 1 c a m (chart E δ P))
    (ht : Bound (axis 1) (tableOf E 1 c a m (chart E δ P)) r) :
    Bound (inward 2 1) (slant δ (cross r (tableOf E 1 c a m (chart E δ P)))) (-↑r) := by
  let U := tableOf E 1 c a m (chart E δ P)
  have hh : Bound (inward 2 1)
      (slant δ (cross (E+r:ℤ) (near c a m^E*(x K^E*U)))) (-↑r) := by
    unfold U
    rw [h.return_eq hl,map_sum,map_sum]
    apply bound_sum
    intro d hd
    have hu := h.high d hd
    rw [wt_ordinary,degree_pair] at hu
    obtain ⟨v,_,h₁,h₂⟩ := h.middle_hit hd
    exact slant_term δ c a m _ (by omega) (by omega) _
  rw [show (E+r:ℤ) = E*1+(E*0+r) by omega,
    cross_mul ((near_bound c a m).pow _) (((x_bound K).pow E).mul ht),
    cross_mul ((x_bound K).pow E) ht,cross_pow (x_bound K),cross_pow (near_bound c a m),
    cross_x,map_mul,map_mul,map_pow,map_pow] at hh
  by_cases hn : slant δ (cross r U) = 0
  · change Bound _ (slant δ (cross r U)) _
    rw [hn]; exact bound_zero _ _
  obtain ⟨l,hl'⟩ := top_exists (inward 2 1) hn
  have hx := ((minus_top (slant_near δ c a m)).pow E).mul
    (((minus_top (slant_y δ)).pow E).mul hl')
  have := hx.le hh
  exact hl'.bound.mono (by omega)

theorem Sheet.slant_bound (h : Sheet s δ z c a m U) :
    Bound (inward 2 1) (slant δ (cross ↑(2*s) U)) (-↑(2*s:ℕ)) := by
  obtain ⟨P,hp,he,hl,_⟩ := h.origin
  subst U
  exact hp.slant_bound hl h.height

def trim (a m : K) := subst (x K) (y K-C m*x K-C a*x K^2)

theorem near_horizontal (c a m : K) : Bound (axis 0) (near c a m) 3 := by
  have hx : Bound (axis 0) (x K) 1 := bound_x _ _
  exact ((((bound_C _ _).mono (by decide)).add ((hx.C_mul a).mono (by decide))).add
    (((hx.pow 2).C_mul m).mono (by decide))).add ((bound_y _ _).mul (hx.pow 3))

theorem reverse_near (c a m : K) :
    reindex (axis 0) 3 1 (near c a m) =
      y K+C m*x K+C a*x K^2+C c*x K^3 := by
  have hx : Bound (axis 0) (x K) 1 := bound_x K _
  have hy : Bound (axis 0) (y K) 0 := bound_y K _
  have hx' : reindex (axis 0) 1 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_axis]
  have hy' : reindex (axis 0) 0 1 (y K) = y K := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    simp [wt_axis,monomial_pair]
  rw [near,map_add,map_add,map_add,reindex_C,reindex_C_mul,reindex_C_mul,
    hx.reindex_raise (by decide : (1:ℤ) ≤ 3),
    (hx.pow 2).reindex_raise (by decide : (↑(2:ℕ):ℤ)*1 ≤ 3),hx.reindex_pow,
    show reindex (axis 0) 3 1 (y K*x K^3) = _ from hy.reindex_mul (hx.pow 3) 1,
    hx.reindex_pow,hx',hy']
  norm_num
  ring

theorem low_back (h : Bound (dir 1 3) P ↑(E+s)) (hv : Bound (axis 0) P E)
    (hw : Bound (axis 0) U s) (he : x K^E*U = subst (x K) (near c a m) P) :
    Bound (inward 3 1) (trim a m (back s U)) (-↑s) := by
  have hx : Bound (axis 0) (x K) 1 := bound_x K _
  have hx' : reindex (axis 0) 1 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_axis]
  have hu := congrArg (reindex (axis 0) ↑(E+s) 1) he
  rw [h.reindex_subst hx (near_horizontal c a m) hx',
    show (↑(E+s):ℤ) = E*1+s by omega,(hx.pow E).reindex_mul hw,hx.reindex_pow,hx',
    one_pow,one_mul,dir_one,reverse_near] at hu
  rw [back,hu,trim,subst_subst,subst_x,map_add,map_add,map_add,map_mul,map_mul,map_mul,
    map_pow,map_pow,subst_x,subst_C,subst_C,subst_C,subst_y,
    show y K-C m*x K-C a*x K^2+C m*x K+C a*x K^2+C c*x K^3 =
      y K+C c*x K^3 by ring]
  apply Bound.subst _ (bound_x _ _)
    ((bound_y _ _).add (((bound_x K _).pow 3).C_mul c))
  intro d hd
  obtain ⟨u,hu',rfl⟩ := reindex_hit hd
  have ht := hv _ hu'
  rw [wt_axis] at ht
  rw [wt_inward,idx_left,idx_right,wt_dir]
  omega

theorem Sheet.trim_bound (h : Sheet s δ z c a m U) :
    Bound (inward 3 1) (trim a m (back s U)) (-↑s) := by
  obtain ⟨P,hp,he,hl,hu⟩ := h.origin
  subst U
  apply low_back _ _ h.width hl.eqn
  · rw [show 6*s+s = 7*s by omega]; exact hu.weight
  intro d hd
  obtain ⟨v,_,rfl⟩ := reindex_hit hd
  rw [wt_axis,idx_left,wt_axis]
  omega

end J2.TwoTen.Ten
