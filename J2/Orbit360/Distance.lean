module

public import J2.Orbit360.Nest

/-! # Comparing the scales of disjoint fibres -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

theorem subtype_ne (hd : d ≠ 0) : O.subtype d ≠ 0 := fun h =>
  hd (O.subtype_injective (by rwa [map_zero]))

theorem quotient_red (a b : O) (hb : residue O b ≠ 0) :
    Red O (O.subtype a/O.subtype b) (residue O a / residue O b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (show Red O (O.subtype a) (residue O a) from ⟨a,rfl,rfl⟩).mul
    ((show Red O (O.subtype b) (residue O b) from ⟨b,rfl,rfl⟩).inv hb)

theorem compare_scales {l : ℕ}
    (ht : Resolved T x y w c a d) (hm : Resolved M x y' w c b e)
    (hn : 1 < T.card) (hl : (T.card-1)*l < M.card-1) :
    Red O (O.subtype d/(O.subtype e)^l) 0 := by
  obtain ⟨p,hp,hp'⟩ := ht.size
  obtain ⟨q,_,hq'⟩ := hm.size
  have ha : residue O p ≠ 0 := (residue_ne_zero_iff_isUnit p).mpr hp
  have he := subtype_ne hm.ne
  have h₀ : Red O (O.subtype e) 0 := ⟨_,rfl,hm.small⟩
  have hh := (h₀.pow (M.card-1-(T.card-1)*l)).mul (quotient_red q p ha)
  rw [zero_pow (by omega : M.card-1-(T.card-1)*l ≠ 0),zero_mul] at hh
  apply Red.small_of_power (n := T.card-1) _ (by omega)
  convert hh using 1
  have h₁ := congrArg O.subtype (hp'.symm.trans hq')
  rw [map_mul,map_mul,map_pow,map_pow] at h₁
  have hp₁ := subtype_ne hp.ne_zero
  rw [div_pow,← pow_mul,mul_comm l,← mul_div_assoc]
  apply (div_eq_div_iff (pow_ne_zero _ he) hp₁).mpr
  rw [h₁,mul_right_comm,← pow_add,Nat.sub_add_cancel hl.le]

theorem Nest.pair (h : Nest f u S T x y t a d c) (hi : i ∈ S) :
    i = t*O.subtype (x i-x 0) := by
  simpa using h.affine i hi 0 (h.sub (Finset.mem_insert_self ..))

theorem Nest.diff (h : Nest f u S T x y t a d c) (hi : i ∈ T) (hj : j ∈ T) :
    i-j = t*O.subtype d*O.subtype (y i-y j) := by
  have hs : T ⊆ S := by rw [h.fibre]; exact fibre_sub _ _ _
  rw [h.affine _ (hs hi) _ (hs hj),h.close.scale i hi,h.close.scale j hj,
    add_sub_add_left_eq_sub,← mul_sub,map_mul,mul_assoc]

theorem Nest.single (h : Nest f u S T x y t a d c) (hi : i ∈ T) :
    i = t*O.subtype d*O.subtype (y i-y 0) := by simpa using h.diff hi h.zero

theorem Nest.gap (h : Nest f u S T x y t a d c) (hi : i ∈ u) (hi' : i ∈ T) :
    residue O (y i-y 0) ≠ 0 := by
  rw [map_sub,sub_ne_zero]
  exact fun he => h.light.nz ((h.close.distinct hi' h.zero he : i = 0) ▸ hi)

theorem Nest.radii (h : Nest f u S T x y t a d c) (hi : i ∈ u) (s : O) :
    Red O (t*O.subtype d*O.subtype s/i)
      (if i ∈ T then residue O s/(red y i-red y 0) else 0) := by
  split
  · rename_i ht
    have hn := mul_ne_zero h.width (subtype_ne h.close.ne)
    have he := quotient_red s _ (h.gap hi ht)
    rw [map_sub] at he
    rw [show t*O.subtype d*O.subtype s/i = O.subtype s/O.subtype (y i-y 0) by
      conv_lhs => rw [h.single ht,mul_div_mul_left _ _ hn]]
    exact he
  rename_i hf
  have hb : residue O (x i-x 0) ≠ 0 := by
    rw [map_sub,sub_ne_zero]
    exact h.other (h.root hi) hf
  have he := quotient_red (d*s) _ hb
  rw [map_mul,map_mul,h.close.small,zero_mul,zero_div] at he
  rw [show t*O.subtype d*O.subtype s/i = O.subtype d*O.subtype s/O.subtype (x i-x 0) by
    conv_lhs => rw [h.pair (h.root hi),mul_assoc,mul_div_mul_left _ _ h.width]]
  exact he

end J2.Orbit360
