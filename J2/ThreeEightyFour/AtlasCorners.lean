module

public import J2.ThreeEightyFour.AtlasWidth
public import J2.Residue.Directional
public import J2.Residue.Unpad

/-! # Two supporting directions and the surviving terminal corner after inversion -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Single21
open MvPolynomial Residue

variable {K : Type*} [Field K] {P W : Plane K} {h e i j l : ℕ} {m : ℤ}

theorem End.vertex (g : End h e P) (hm : Mode h) :
    idx (A h*e) (e*count h) ∈ P.support := by
  obtain ⟨R,hR,hs,_⟩ := g.endAt
  have he : B h*(A h*e) + A h*(e*count h) = 0 + A h*(e*24) := by
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A,B,count] <;> omega
  have hx : entry R 0 (e*count h) ≠ 0 := mem_support_iff.mp hs.mem
  apply mem_support_iff.mpr
  change entry P _ _ ≠ 0
  rw [← entry_zoom (A h) (show 0 < B h by unfold B; omega),he,hR,entry_pad]
  exact hx

theorem turn_mem_of (hp : Bound ordinary P m) (he : (i:ℤ)+j+l = m)
    (hv : idx i j ∈ P.support) : idx i l ∈ (turn m P).support := by
  apply mem_support_iff.mpr
  rw [P.as_sum,map_sum,coeff_sum,Finset.sum_eq_single_of_mem (idx i j) hv]
  · rw [turn_monomial,coeff_monomial,wt_ordinary,degree_pair,idx_left,idx_right,
      Nat.cast_add,show m-((i:ℤ)+j) = ↑l by omega,Int.toNat_natCast,ite_eq_left rfl]
    exact mem_support_iff.mp hv
  intro t ht hn
  have hh := hp t ht
  rw [wt_ordinary,degree_pair] at hh
  rw [turn_monomial,coeff_monomial,ite_eq_right]
  intro h'
  rw [wt_ordinary,degree_pair,idx_eq_iff] at h'
  apply hn
  exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)

theorem End.last (g : End h e P) (hm : Mode h) (hp : Bound ordinary P (↑(32*e:ℕ))) :
    idx (A h*e) ((8-h)*e) ∈ (turn (↑(32*e:ℕ)) P).support := by
  refine turn_mem_of hp ?_ (g.vertex hm)
  rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A,count] <;> omega

theorem End.high (g : End h e P) (hm : Mode h) (hp : Bound ordinary P (↑(32*e:ℕ))) :
    Bound (dir 1 4) (turn (↑(32*e:ℕ)) P) (↑(33*e:ℕ)) := by
  intro d hd
  obtain ⟨n,hn,rfl⟩ := turn_hit hd
  have ht := g.cap hm n hn
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),
    wt_ordinary,degree_pair]
  omega

theorem End.top (g : End h e P) (hm : Mode h) (hp : Bound ordinary P (↑(32*e:ℕ))) :
    Bound (dir h (A h)) (turn (↑(32*e:ℕ)) P) (↑(A h*(8*e):ℕ)) := by
  intro d hd
  obtain ⟨n,hn,rfl⟩ := turn_hit hd
  have ht := g.upper n hn
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp n hn)),
    wt_ordinary,degree_pair]
  rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A,B] at ht ⊢ <;> omega

theorem retained (ho : Offset W 3) (hp : Bound (dir 1 4) P m) {d : Exponent}
    (he : wt (dir 1 4) d = m) : d ∈ (slide W P).support ↔ d ∈ P.support := by
  have hl : Bound (dir 1 4) W 3 := by
    intro t ht
    obtain ⟨hx,hy⟩ := ho.exponents ht
    rw [wt_dir,hy]
    omega
  have hv : Bound (dir 1 4) (y K+W) (dir 1 4 1) := ho.bound (by decide) (by decide)
  have hh : face (dir 1 4) m (slide W P) = face (dir 1 4) m P := by
    rw [slide,hp.face_subst (bound_x _ _) hv,map_add,hl.face_zero (by decide),
      add_zero,(isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,subst_id]
  have := congrArg (fun S : Plane K => d ∈ S.support) hh
  simpa only [mem_face_iff,he,and_true,eq_iff_iff] using this

def out (m : ℕ) (W P : Plane K) :=
  reindex (inward 4 1) (-(m:ℤ)) 1 (slide W (turn m P))

structure Shape (h e : ℕ) (P : Plane K) : Prop where
  width : Bound (axis 0) P e
  top : Bound (dir h 1) P (↑(8*e:ℕ))
  last : idx e ((8-h)*e) ∈ P.support
  vanishes : entry P e 0 = 0

theorem End.shape (g : End h e P) (hm : Mode h) (he : 0 < e) (ho : Offset W 3)
    (hp : Bound ordinary P (↑(32*e:ℕ)))
    (hb : Bound (inward 4 1) (slide W (turn (↑(32*e:ℕ)) P)) (-(↑(32*e:ℕ):ℤ))) :
    Shape h e (out (32*e) W P) := by
  have hh := g.high hm hp
  have hf : Bound (dir 1 4) (slide W (turn (↑(32*e:ℕ)) P)) (↑(33*e:ℕ)) :=
    hh.subst (bound_x _ _) (ho.bound (by decide) (by decide))
  have ht : Bound (dir h (A h)) (slide W (turn (↑(32*e:ℕ)) P)) (↑(A h*(8*e):ℕ)) :=
    (g.top hm hp).subst (bound_x _ _) (ho.bound (by simp) (by simp [A]; omega))
  unfold inward at hb
  unfold out inward
  constructor
  · intro d hd
    obtain ⟨t,h,rfl⟩ := reindex_hit hd
    have hw := hf t h
    rw [wt_dir] at hw
    rw [wt_axis,idx_left,Int.toNat_of_nonneg (sub_nonneg.mpr (hb t h)),wt_dir]
    omega
  · intro d hd
    obtain ⟨t,h',rfl⟩ := reindex_hit hd
    have hw := ht t h'
    rw [wt_dir] at hw
    rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hb t h')),wt_dir]
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A] at hw ⊢ <;> omega
  · apply mem_support_iff.mpr
    change entry _ _ _ ≠ 0
    rw [hb.dir_entry (i := A h*e) (by decide) (by
      rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A] <;> omega)]
    exact mem_support_iff.mp ((retained ho hh (by
      rw [wt_dir,idx_left,idx_right]
      rcases hm with rfl|rfl|rfl|rfl <;> norm_num [A] <;> omega)).mpr (g.last hm hp))
  · rw [hb.dir_entry (i := 33*e) (by decide) (by omega)]
    by_contra hn
    have hs := (retained ho hh (d := idx (33*e) 0) (by simp [wt_dir])).mp
      (mem_support_iff.mpr hn)
    have ht' := hp.turn_bound _ hs
    rw [wt_ordinary,degree_pair,idx_left,idx_right] at ht'
    omega

end J2.ThreeEightyFour.Atlas
