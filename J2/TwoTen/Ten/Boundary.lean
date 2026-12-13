module

public import J2.TwoTen.Ten.Table

/-! # Recovering the old chart at infinity in the w direction -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P U V : Plane K} {s r E : ℕ} {δ z c a m : K}

def cross (e : ℤ) := reindex (K := K) (axis 1) e 0

theorem cross_x : cross 0 (x K) = y K := by
  rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],cross,reindex_term,wt_axis]
  simp

theorem cross_y : cross 1 (y K) = 1 := by
  rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],cross,reindex_term,wt_axis]
  simp

theorem cross_horiz (h : Bound (axis 1) U 0) : cross 1 U = x K*cross 0 U := by
  rw [cross,h.reindex_raise (by decide)]
  simp [cross]

def branch (δ : K) (U : Plane K) := C δ*x K+(1+x K)*U

theorem unit_bound (K : Type*) [Field K] (w : Weight) : Bound w (1 : Plane K) 0 := by
  simpa using bound_C w (1:K)

def inY (δ : K) := C δ+x K*(1+y K)

theorem inY_bound (δ : K) : Bound (axis 1) (inY δ) 1 :=
  ((bound_C _ _).mono (by decide)).add ((bound_x _ _).mul
    (((unit_bound K _).mono (by decide)).add (bound_y _ _)))

theorem cross_inY (δ : K) : cross 1 (inY δ) = branch δ (y K) := by
  have hu : Bound (axis 1) (1+y K) 1 :=
    ((unit_bound K _).mono (by decide)).add (bound_y _ _)
  have hv : cross 1 (1+y K) = x K+1 := by
    rw [map_add,cross_y,← map_one (C : K →+* Plane K),cross,reindex_C]
    simp
  have hx : Bound (axis 1) (x K) 0 := bound_x K _
  have ht : cross 1 (x K*(1+y K)) = cross 0 (x K)*cross 1 (1+y K) :=
    hx.reindex_mul hu 0
  rw [inY,map_add,ht,hv,cross_x,branch,show cross 1 (C δ) = C δ*x K by
    rw [cross,reindex_C]; simp]
  ring

theorem Box.origin (h : Box P E r δ) :
    y K^E*atZ E 1 (chart E δ P) =
      cross E (subst (x K) (inY δ) (middle E P)) := by
  have hx : Bound (axis 1) (x K) 0 := bound_x K _
  have hh : Bound (axis 1) (center 1 (chart E δ P)) E :=
    h.large.subst (bound_x _ _) (bound_center (by decide) _)
  have he : x K^E*chart E δ P = zoom 1 1 (center δ (middle E P)) := (zoom_eq h.low).symm
  have he' : x K^E*center 1 (chart E δ P) = subst (x K) (inY δ) (middle E P) := by
    have ht := congrArg (center (1:K)) he
    simp only [zoom,center,map_mul,map_pow,map_add,subst_subst,subst_x,subst_y,subst_C,
      pow_one,map_one] at ht
    rw [center,map_one,ht,inY,add_comm (y K) 1,add_comm (C δ)]
  rw [← he',cross,show (E:ℤ) = E*0+E by omega,(hx.pow E).reindex_mul hh,hx.reindex_pow]
  rw [show reindex (axis 1) 0 0 (x K) = _ from cross_x]
  rfl

theorem Box.return_eq (h : Box P E r δ) (hl : LowSide E 1 c a m (chart E δ P)) :
    near c a m^E*(x K^E*tableOf E 1 c a m (chart E δ P)) =
      ∑ v ∈ (middle E P).support, C ((middle E P).coeff v) *
        (x K^(E-v 1) * (near c a m^v 0 * branch δ (near c a m)^v 1)) := by
  rw [hl.eqn,show near c a m^E = subst (x K) (near c a m) (y K^E) by rw [map_pow,subst_y],
    ← map_mul,h.origin]
  conv_lhs => rw [(middle E P).as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := h.height v hv
  rw [cross,reindex_subst_term (bound_x K (axis 1)) (inY_bound δ) hv',
    show reindex (axis 1) (axis 1 0) 0 (x K) = _ from cross_x,
    show reindex (axis 1) (axis 1 1) 0 (inY δ) = _ from cross_inY δ,
    wt_axis,show (↑E-(v 1:ℤ)).toNat = E-v 1 by omega]
  simp only [branch,map_mul,map_pow,map_add,map_one,subst_x,subst_y,subst_C]

theorem x_bound (K : Type*) [Field K] : Bound (axis 1) (x K) 0 := bound_x K _

theorem near_bound (c a m : K) : Bound (axis 1) (near c a m) 1 := by
  have hu : Bound (axis 1) (C c+C a*x K+C m*x K^2) 0 :=
    ((bound_C _ _).add ((x_bound K).C_mul a)).add (((x_bound K).pow 2).C_mul m)
  exact (hu.mono (by decide)).add ((bound_y _ _).mul ((x_bound K).pow 3))

theorem cross_x_pow (k : ℕ) : cross 0 (x K^k) = y K^k := by
  unfold cross
  simpa only [mul_zero,show reindex (axis 1) 0 0 (x K) = _ from cross_x]
    using (x_bound K).reindex_pow 0 k

theorem cross_near (c a m : K) : cross 1 (near c a m) =
    x K*(C c+C a*y K+C m*y K^2)+y K^3 := by
  have hu : Bound (axis 1) (C c+C a*x K+C m*x K^2) 0 :=
    ((bound_C _ _).add ((x_bound K).C_mul a)).add (((x_bound K).pow 2).C_mul m)
  have ht : cross 1 (y K*x K^3) = cross 1 (y K) * cross 0 (x K^3) :=
    (bound_y K (axis 1)).reindex_mul ((x_bound K).pow 3) 0
  rw [near,map_add,cross_horiz hu,ht,cross_x_pow,cross_y,one_mul,map_add,map_add,
    show cross 0 (C c) = C c by simp [cross,reindex_C]]
  unfold cross
  rw [reindex_C_mul,reindex_C_mul,show reindex (axis 1) 0 0 (x K) = _ from cross_x,
    show reindex (axis 1) 0 0 (x K^2) = _ from cross_x_pow 2]

theorem branch_bound (δ : K) (h : Bound (axis 1) U 1) :
    Bound (axis 1) (branch δ U) 1 := by
  have hu := (unit_bound K (axis 1)).add (x_bound K)
  exact (((x_bound K).C_mul δ).mono (by decide)).add (hu.mul h)

theorem cross_branch (δ : K) (h : Bound (axis 1) U 1) :
    cross 1 (branch δ U) = C δ*x K*y K+(1+y K)*cross 1 U := by
  have hu := (unit_bound K (axis 1)).add (x_bound K)
  have hh : cross 1 ((1+x K)*U) = cross 0 (1+x K)*cross 1 U := hu.reindex_mul h 0
  rw [branch,map_add,hh,map_add,cross_x,cross_horiz ((x_bound K).C_mul δ),
    show cross 0 (1:Plane K) = 1 by rw [← map_one (C : K →+* Plane K),cross,reindex_C]; simp,
    show cross 0 (C δ*x K) = C δ*y K by rw [cross,reindex_C_mul]; exact congrArg (C δ * ·) cross_x]
  ring

def slant (δ : K) := subst (x K) (y K-1-C δ*x K)

theorem minus_top (h : Bound (inward 2 1) (U+1) (-1)) :
    Top (inward 2 1) U 0 := by
  have hc : Top (inward 2 1) (1 : Plane K) 0 := by
    simpa using top_C (inward 2 1) (one_ne_zero (α := K))
  refine ⟨nonpos _ 2 1,fun he => hc.ne ?_⟩
  have hh := h.face_zero (by decide : (-1:ℤ) < 0)
  rwa [map_add,he,zero_add] at hh

theorem slant_y (δ : K) : Bound (inward 2 1) (slant δ (y K)+1) (-1) := by
  rw [slant,subst_y,sub_right_comm,sub_add_cancel]
  exact ((bound_y _ _).mono (by decide)).sub ((bound_x _ _).C_mul _)

theorem slant_near (δ c a m : K) :
    Bound (inward 2 1) (slant δ (cross 1 (near c a m))+1) (-1) := by
  let T := slant δ (y K)
  rw [cross_near,map_add,map_mul,map_pow,show slant δ (x K) = x K from subst_x _ _,add_assoc,
    show T^3+1 = (T+1)*(T^2-T+1) by ring]
  exact ((bound_x K _).mul (nonpos _ 2 1)).add ((slant_y δ).mul (nonpos _ 2 1))

theorem slant_branch (δ c a m : K) :
    Bound (inward 2 1) (slant δ (cross 1 (branch δ (near c a m)))) (-2) := by
  let T := slant δ (y K)
  let V := slant δ (cross 1 (near c a m))
  rw [cross_branch δ (near_bound c a m),map_add,map_mul,map_mul,map_mul,map_add,map_one,
    show slant δ (x K) = x K from subst_x _ _,show slant δ (C δ) = C δ from subst_C ..,
    show C δ*x K*T+(1+T)*V = (T+1)*(C δ*x K+(V+1))-y K by
      simp only [T,slant,subst_y]; ring]
  exact ((slant_y δ).mul (((bound_x _ _).C_mul δ).add (slant_near δ c a m))).sub (bound_y _ _)

end J2.TwoTen.Ten
