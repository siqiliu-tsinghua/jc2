module

public import J2.Split360.Nine.Prefix

/-! # The normalized polynomial at infinity -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def mix (r s : K[X]) := subst (x K) (along r*y K+along s)

private theorem pair_swap (b : K) :
    reindex (dir 1 1) 2 1 (along (pair b))=along (revPair b) := by
  have h : Bound (dir 1 1) (x K) 1 := bound_x K _
  have hc : Bound (dir 1 1) (MvPolynomial.C b) 1 := (bound_C _ _).mono (by decide)
  have he : reindex (dir 1 1) 1 1 (x K) = 1 := reindex_x K _
  rw [pair,map_mul,map_sub,along_X,along_C,show (2:ℤ)=1+1 by decide,
    h.reindex_mul (h.sub hc),map_sub,he,reindex_C,revPair,map_sub,map_one,map_mul,
    along_C,along_X]
  norm_num

theorem pair_power (b : K) (n : ℕ) :
    reindex (dir 1 1) ((n:ℤ)*2) 1 (along (pair b^n))=along (revPair b^n) := by
  have ht : Bound (dir 1 1) (along (pair b)) 2 := along_degree (pair_deg b).le 1
  rw [map_pow along,map_pow along,ht.reindex_pow,pair_swap]

private theorem first_swap (h : Normalized P b u F)
    (hp : Bound (dir 1 1) P ↑(216:ℕ)) (hf : f.natDegree ≤ 7)
    (he : reindex (dir 1 1) 7 1 (along f)=along q) :
    mix (revPair b^3) (-q) (reindex (dir 1 7) 252 1 (translateY f F)) =
      along (revPair b^18)*(MvPolynomial.C u*atInfinity 216 P) := by
  have hx : Bound (dir 1 1) (x K) (dir 1 7 0) := bound_x K _
  have hv := ((along_degree (pair_deg b).le 1).pow 3).mul (bound_y K _)
  have hy : Bound (dir 1 1) (along (pair b^3)*y K-along f) (dir 1 7 1) := by
    rw [map_pow]
    exact hv.sub (along_degree hf 1)
  have hd : Bound (dir 1 7) (translateY f F) 252 :=
    h.bound.subst (bound_x _ _) ((bound_y _ _).add (along_degree hf 7))
  have hs := hd.reindex_subst hx hy (i:=1) (reindex_x K _)
  have ht : reindex (dir 1 1) (dir 1 7 1) 1 (along (pair b^3)*y K-along f) =
      along (revPair b^3)*y K+along (-q) := by
    have hr : Bound (dir 1 1) (along (pair b^3)) (↑(3:ℕ)*2) := by
      rw [map_pow];exact (along_degree (pair_deg b).le _).pow _
    have hj : reindex (dir 1 1) 1 1 (y K)=y K := by
      simpa using reindex_ypow K (dir 1 1) 1
    rw [map_sub,dir_one,he,map_neg,← sub_eq_add_neg]
    rw [show (7:ℤ)=↑(3:ℕ)*2+dir 1 1 1 by decide,
      hr.reindex_mul (bound_y _ _),pair_power,dir_one,hj]
  rw [ht,translateY,subst_subst,subst_x,map_add,subst_y,subst_along,sub_add_cancel] at hs
  rw [mix,translateY,← hs,show subst (x K) (along (pair b^3)*y K) F=scaleY (pair b^3) F from rfl]
  rw [h.same]
  have hm : Bound (dir 1 1) (along (pair b^18)) (↑(18:ℕ)*2) := by
    rw [map_pow]; exact (along_degree (pair_deg b).le _).pow _
  rw [show (252:ℤ)=↑(18:ℕ)*2+↑(216:ℕ) by decide,hm.reindex_mul (hp.C_mul u),
    pair_power,reindex_C_mul,atInfinity]

theorem exchange (h : Normalized P b u F)
    (hp : Bound (dir 1 1) P ↑(216:ℕ)) (hf : Prefix b p f)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P))) :
    ∃ W, mix (revPair b^3) W (zoom 6 1 (reindex (dir 1 7) 252 1 (translateY f F))) =
      x K^216*(along (revPair b^18)*(MvPolynomial.C u*last p 216 P)) := by
  obtain ⟨q,W,hq,hw⟩ := hf.endTerm
  have hh := first_swap h hp hf.short hq
  let t := subst (x K) (x K^6*y K+along p)
  have hz : t (atInfinity 216 P)=x K^216*last p 216 P := by
    have hu := zoom_eq (a:=6) (b:=1) ht
    rw [zoom,pow_one,translateY,subst_subst,subst_x,map_add,subst_y,subst_along] at hu
    exact hu
  have hh' := congrArg t hh
  rw [map_mul,map_mul,hz] at hh'
  refine ⟨W,?_⟩
  unfold t at hh'
  rw [mix,subst_subst,subst_x,map_add,map_mul,subst_along,subst_y,subst_along,
    subst_along,subst_C] at hh'
  have hs := congrArg along hw
  rw [map_sub,map_mul,map_mul,map_pow _ X,along_X] at hs
  rw [mix,zoom,pow_one,subst_subst,subst_x,map_mul,map_pow,subst_x,subst_y,
    show x K^6*(along (revPair b^3)*y K+along W)=
      along (revPair b^3)*(x K^6*y K+along p)+along (-q) from by
        rw [map_neg];linear_combination -hs,hh']
  ring

end J2.Split360.Nine
