module

public import J2.Twelve375.Source
public import J2.OneTwentySix.Edge

/-! # The degree bounds, normalization and the central vanishing equation -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {p : K}

structure Plate (P : Plane K) (k : ℕ) (p : K) : Prop where
  total : Bound ordinary P (↑(3*k:ℕ))
  high : Bound (dir 1 2) P (↑(4*k:ℕ))
  edge : edgeValue P k p = 0
  central : p = 0 → entry P (2*k) k = 0

structure Sheet (P : Plane K) (k : ℕ) (p : K) : Prop extends Plate P k p where
  low : Bound (inward 2 3) P (-↑(4*k:ℕ))
  lead : entry P 0 (2*k) = 1

theorem Window.plate (h : Window P k z) (hk : 0 < k)
    (hv : Light.Deep 5 (15*k) (translateY f (turn (↑(15*k:ℕ)) P))) :
    let t := Jet.ofPoly f
    Plate (t.out k P) k (-t.a) := by
  intro t
  have hb := h.reduced hv
  exact ⟨hb.turn_bound,h.high t hb,h.edge_zero hk t hb,h.central_zero hk t hb⟩

theorem center_top (h : Plate P k p) (hn : border P ≠ 0)
    (hc : Bound (inward 2 3) (center c P) (-↑(4*k:ℕ))) :
    entry (center c P) 0 (2*k) ≠ 0 := by
  have he := mt (Polynomial.comp_X_add_C_eq_zero_iff (p := border P) (t := c)).mp hn
  rw [← border_center] at he
  have hd := h.high.subst (bound_x K _) (bound_center (by decide) c)
  have hh := Polynomial.coeff_natDegree (p := border (center c P))
  have hp := hh.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr he)
  rw [border_coeff] at hp
  have hu := hd _ (mem_support_iff.mpr hp)
  have hl := hc _ (mem_support_iff.mpr hp)
  rw [wt_dir,idx_left,idx_right] at hu
  rw [wt_inward,idx_left,idx_right] at hl
  rwa [show (border (center c P)).natDegree = 2*k by omega] at hp

theorem Plate.translate (h : Plate P k p) {T : Plane K}
    (ht : Bound ordinary T 1) (hl : Bound (dir 1 2) T 1) :
    Plate (subst (x K) (y K+T) P) k p := by
  have hy := bound_y K (dir 1 2)
  have hv := hy.add (hl.mono (by decide))
  have hf := h.high.face_subst (bound_x K _) hv
  rw [map_add,hl.face_zero (by decide),add_zero,
    show face (dir 1 2) (dir 1 2 1) (y K) = y K from
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,
    show face (dir 1 2) (dir 1 2 0) (x K) = x K from
      (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,subst_id] at hf
  refine ⟨h.total.subst (bound_x K _) ((bound_y K _).add ht),h.high.subst (bound_x K _) hv,?_,?_⟩
  · rw [edgeValue,hf]; exact h.edge
  have he : wt (dir 1 2) (idx (2*k) k) = ↑(4*k:ℕ) := by rw [wt_dir,idx_left,idx_right]; omega
  rw [← entry_face he,hf,entry_face he]
  exact h.central

theorem Plate.scale (h : Plate P k p) {p' : K} (u : K) (ha : a ≠ 0) (he : b*p' = a^2*p) :
    Plate (dilate a b u P) k p' := by
  refine ⟨h.total.dilate _ _ _,h.high.dilate _ _ _,?_,?_⟩
  case refine_2 =>
    intro hz
    rw [hz,mul_zero] at he
    rw [entry_dilate,h.central ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ha)),mul_zero]
  suffices edgeValue (dilate a b u P) k p' = C u*C a^(4*k)*edgeValue P k p by
    rw [this,h.edge,mul_zero]
  have hx := (bound_x K (dir 1 2)).C_mul a
  have hy := (bound_y K (dir 1 2)).C_mul b
  rw [edgeValue,edgeValue,dilate,face_C_mul,h.high.face_subst hx hy,face_C_mul,face_C_mul,
    show face (dir 1 2) (dir 1 2 1) (y K) = y K from
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,
    show face (dir 1 2) (dir 1 2 0) (x K) = x K from
      (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
    map_mul,subst_C,subst_subst,map_mul,map_mul,subst_C,subst_C,subst_x,subst_y,mul_one,
    ← map_mul,he,map_mul,map_pow,mul_assoc]
  congr 1
  generalize hg : face (dir 1 2) (↑(4*k:ℕ)) P = G
  have hw := homogeneous_face (dir 1 2) (↑(4*k:ℕ)) P
  rw [hg] at hw
  rw [G.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hs : wt (dir 1 2) d = ↑(4*k:ℕ) := hw (mem_support_iff.mp hd)
  rw [wt_dir] at hs
  simp only [monomial_pair,map_mul,map_pow,subst_C,subst_x,subst_y,mul_pow,one_pow,one_mul,← pow_mul]
  rw [show C a^(4*k) = C a^(d 0)*C a^(2*d 1) by
    rw [← pow_add,show d 0+2*d 1 = 4*k by omega]]
  ring

end J2.Twelve375
