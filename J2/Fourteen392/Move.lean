module

public import J2.Fourteen392.Fibre

/-! # Moving a fourfold point to the origin -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

open ClockReduction Orbit360
variable {u s : Finset K}

omit [CharZero K] [IsAlgClosed K] in
theorem Twelve.test_at (h : Twelve P Q f J) (z : K) (hi : i+j ≤ 4) :
    AtIndex P ((y K-MvPolynomial.C z)^i*y K^j*Q) 36 160 3 0 := by
  induction i generalizing j with
  | zero => simpa using h.direct j (by omega)
  | succ i ih =>
    have hg := (ih (j := j) (by omega)).scale_zero (one_ne_zero : (1:K) ≠ 0) (-z)
    rw [map_one,one_mul] at hg
    obtain ⟨B,R,hb,hr⟩ := ih (j := j+1) (by omega)
    obtain ⟨D,S,hd,hs⟩ := hg
    have he := hb.border_of_degree (by decide) (h.monic.pow 3)
      (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
    have he' := hd.border_of_degree (by decide) (h.monic.pow 3)
      (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
    have ht := hb.plus hd (he.trans he'.symm)
    rw [map_neg] at ht
    refine ⟨B,R+S,?_,by rw [entry_add,hr,hs,add_zero]⟩
    convert ht using 1
    ring

omit [CharZero K] [IsAlgClosed K] in
theorem Twelve.move (h : Twelve P Q f J) (z : K) :
    Twelve (center z P) (center z Q) (f.comp (X+C z)) J := by
  refine ⟨h.translate z,h.width.subst (bound_x _ _) (bound_center (by decide) z),
    h.widthQ.subst (bound_x _ _) (bound_center (by decide) z),?_,?_,?_⟩
  · intro t
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
    exact h.orders _
  · obtain ⟨w,hw⟩ := h.single
    exact ⟨w-z,by rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C,sub_add_cancel,hw]⟩
  intro i hi
  obtain ⟨B,R,hb,hr⟩ := h.test_at z (i := i) (j := 0) hi
  have hw := hb.shift z
  rw [pow_zero,mul_one,map_mul,map_pow,map_sub,
    show center z (y K) = y K+MvPolynomial.C z from subst_y _ _,
    show center z (MvPolynomial.C z) = MvPolynomial.C z from subst_C _ _ _,add_sub_cancel_right] at hw
  exact ⟨_,_,hw,(shift_entry hb.low (by decide) _ _).trans hr⟩

structure EightSites (f : K[X]) (u : Finset K) : Prop where
  count : u.card = 8
  nz : 0 ∉ u
  roots : f.roots.toFinset = insert 0 u
  order : ∀ z ∈ u, f.rootMultiplicity z = 1
  factor : f = X^4*sites u id

omit [CharZero K] in
theorem eight_sites (h : Mixed f) (hm : f.Monic) (hd : f.natDegree = 12) :
    ∃ u, EightSites f u := by
  let u := f.roots.toFinset.erase 0
  have hn : 0 ∉ u := Finset.notMem_erase _ _
  have hr : f.roots.toFinset = insert 0 u := (Finset.insert_erase
    ((GD.root_mem hm.ne_zero).mpr (by rw [h.1]; decide))).symm
  have hi (z : K) (hz : z ∈ u) : f.rootMultiplicity z = 1 :=
    le_antisymm (h.2 z (Finset.mem_erase.mp hz).1) ((GD.root_mem hm.ne_zero).mp (Finset.mem_of_mem_erase hz))
  have he : f = X^4*ClockReduction.sites u id := by
    have hh := (IsAlgClosed.splits f).eq_prod_roots_of_monic hm
    rw [Finset.prod_multiset_map_count,hr,Finset.prod_insert hn] at hh
    simp only [count_roots,h.1,map_zero,sub_zero] at hh
    refine hh.trans (congrArg (X^4*·) (Finset.prod_congr rfl fun z hz => ?_))
    rw [hi z hz,pow_one]; rfl
  have hx := congrArg natDegree he
  rw [hd,natDegree_mul (pow_ne_zero _ X_ne_zero) (sites_monic _ _).ne_zero,
    natDegree_X_pow,sites_degree] at hx
  exact ⟨u,by omega,hn,hr,hi,he⟩

omit [CharZero K] [IsAlgClosed K] in
theorem EightSites.unit (h : EightSites f u) : (sites u id).eval 0 ≠ 0 := by
  simp only [sites,eval_prod,eval_sub,eval_X,eval_C,id_eq,Finset.prod_ne_zero_iff]
  exact fun i hi => sub_ne_zero.mpr fun he => h.nz (he.symm ▸ hi)

omit [CharZero K] [IsAlgClosed K] in
theorem EightSites.slope (h : EightSites f u) (hz : z ∈ u) :
    eval z (derivative f) = z^4*gap u id z := by
  have he : (sites u id).eval z = 0 := sites_eval id hz
  have he' : eval z (derivative (sites u id)) = gap u id z := sites_derivative id hz
  rw [h.factor,derivative_mul,eval_add,eval_mul,eval_mul,he,mul_zero,zero_add,
    eval_pow,eval_X,he']


end J2.Fourteen392
